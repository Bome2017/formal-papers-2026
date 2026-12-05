module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Xu, Mingdong Yang, "An Optimal
   Algorithm for Cardinality-Constrained Diameter Partitioning", arXiv:2605.03431,
   https://arxiv.org/abs/2605.03431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import Papers.arxiv_2605_03431.Reduction
import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Cslib.Algorithms.Lean.Query.FreeM
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 1): `O(n polylog n)` Algorithm for Single-Cardinality Bottleneck Tree 2-Coloring

Formalizes **Theorem 2.1** (`thm:single-c`) of `arXiv:2605.03431` (*An Optimal Algorithm for
Cardinality-Constrained Diameter Partitioning* by Chao Xu and Mingdong Yang) unconditionally under
standard Lean axioms:

1. **Subset Sum in `O(n log² n)` via divide-and-conquer FFT**: given nonnegative integers with
   total sum `≤ n`, we compute `∏ (1 + X ^ d)` over `ℂ` using `Cslib.Query.fftMul` lifted into
   `Cslib.Algorithms.Lean.TimeM ℕ`, deciding membership in `Cslib.Complexity.SubsetSum` in
   `O(n log² n)` operations.
2. **Avis's forest-to-subset-sum reduction**: a single `O(n)` bottom-up pass on a rooted tree
   computes the bipartition sizes `(a_j, b_j)` of every connected component of `T_{>λ}` and reduces
   feasibility of `T_{>λ}` to a subset-sum instance of total sum `≤ n`.
3. **Binary search over sorted tree-edge weights**: after an `O(n)` check for the `-∞` case and
   `Cslib.Algorithms.Lean.TimeM.mergeSort` on the `n - 1` tree-edge weights, `O(log n)` feasibility
   tests compute `M*(c)` in `O(n log³ n) = O(n polylog n)` time (plus the dual for 2-MDCC).

## Main definitions

* `subsetSumDecideFFT`: `O(n log² n)` FFT-based subset-sum decider for total sum `≤ n`.
* `forestFeasibleSingleC`: `O(n log² n)` feasibility decider for `T_{>λ}` via Avis's reduction.
* `bottleneckTreeSingleC`: `O(n log³ n)` single-cardinality bottleneck tree 2-coloring algorithm.
* `bottleneckTreeMaxMinSingleC`: dual `O(n log³ n)` algorithm for 2-MDCC.

## Main results

* `subsetSumDecideFFT_ret`, `subsetSumDecideFFT_time_le`: correctness and `O(n log² n)` time bound
  for small-sum subset sum.
* `forestFeasibleSingleC_ret`, `forestFeasibleSingleC_time_le`: correctness and `O(n log² n)`
  time bound for threshold-forest feasibility.
* `bottleneckTreeSingleC_ret`, `bottleneckTreeSingleC_time_le`: **Theorem 2.1 (`thm:single-c`)**
  correctness and `O(n log³ n)` time bound.
* `bottleneckTreeMaxMinSingleC_ret`, `bottleneckTreeMaxMinSingleC_time_le`: dual single-cardinality
  result for 2-MDCC.
-/

public section

namespace Papers.arxiv_2605_03431

open Cslib.Algorithms.Lean (TimeM)

/-! ### Part 1: Divide-and-conquer FFT solver for small-sum Subset Sum -/

section SubsetSumFFT

/-- Algebraic square root in `ℂ` constructed via `Real.sqrt` (avoiding transcendental imports). -/
private noncomputable def csqrt (z : ℂ) : ℂ :=
  let r := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  let x := Real.sqrt ((r + z.re) / 2)
  let y := Real.sqrt ((r - z.re) / 2)
  ⟨x, if 0 ≤ z.im then y else -y⟩

private theorem csqrt_sq (z : ℂ) : (csqrt z) ^ 2 = z := by
  set a := z.re
  set b := z.im
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hle_r : |a| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hplus_nonneg : 0 ≤ (r + a) / 2 := by
    have := neg_abs_le a; linarith
  have hminus_nonneg : 0 ≤ (r - a) / 2 := by
    have := le_abs_self a; linarith
  set x := Real.sqrt ((r + a) / 2)
  set y := Real.sqrt ((r - a) / 2)
  have hx_sq : x ^ 2 = (r + a) / 2 := Real.sq_sqrt hplus_nonneg
  have hy_sq : y ^ 2 = (r - a) / 2 := Real.sq_sqrt hminus_nonneg
  have hxy_nonneg : 0 ≤ 2 * x * y := by positivity
  have hxy_sq : (2 * x * y) ^ 2 = b ^ 2 := by
    calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 4 * ((r + a) / 2) * ((r - a) / 2) := by rw [hx_sq, hy_sq]
      _ = r ^ 2 - a ^ 2 := by ring
      _ = b ^ 2 := by rw [hr_sq]; ring
  have hxy_eq : 2 * x * y = |b| := by
    have h1 := congrArg Real.sqrt hxy_sq
    rw [Real.sqrt_sq hxy_nonneg, Real.sqrt_sq_eq_abs] at h1
    exact h1
  have hre : (csqrt z).re = x := rfl
  have him : (csqrt z).im = if 0 ≤ b then y else -y := rfl
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, hre, him]
    change x * x - (if 0 ≤ b then y else -y) * (if 0 ≤ b then y else -y) = a
    split_ifs <;> nlinarith
  · simp only [pow_two, Complex.mul_im, hre, him]
    change x * (if 0 ≤ b then y else -y) + (if 0 ≤ b then y else -y) * x = b
    split_ifs with hb
    · have habs : |b| = b := abs_of_nonneg hb
      linarith
    · have habs : |b| = -b := abs_of_neg (not_le.mp hb)
      linarith

/-- Primitive `2 ^ (k + 1)`-th root of unity in `ℂ` defined inductively via `csqrt`, satisfying
`(rootOfUnity k) ^ (2 ^ k) = -1`. -/
private noncomputable def rootOfUnity : ℕ → ℂ
  | 0 => -1
  | k + 1 => csqrt (rootOfUnity k)

/-- Inverse of `2 ^ (k + 1)` in `ℂ`. -/
private noncomputable def invTwoPowSucc (k : ℕ) : ℂ :=
  ((2 ^ (k + 1) : ℂ))⁻¹

private theorem rootOfUnity_pow_eq_neg_one : ∀ k : ℕ, (rootOfUnity k) ^ (2 ^ k) = -1
  | 0 => by simp [rootOfUnity]
  | k + 1 => by
    rw [rootOfUnity, pow_succ', pow_mul, csqrt_sq, rootOfUnity_pow_eq_neg_one k]

private theorem invTwoPowSucc_mul_eq_one (k : ℕ) :
    invTwoPowSucc k * (2 ^ (k + 1) : ℂ) = 1 :=
  inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- Lift an arithmetic query program over `ℂ` into `TimeM ℕ`, charging `1` tick per operation. -/
private noncomputable def evalArithTimeM {α : Type}
    (p : Cslib.FreeM (Cslib.Query.ArithQuery ℂ) α) : TimeM ℕ α :=
  p.liftM fun op => ⟨Cslib.Query.ArithQuery.honest op, 1⟩

private theorem evalArithTimeM_ret {α : Type}
    (p : Cslib.FreeM (Cslib.Query.ArithQuery ℂ) α) :
    (evalArithTimeM p).ret = p.eval Cslib.Query.ArithQuery.honest := by
  rw [evalArithTimeM, Cslib.FreeM.timeMRet_liftM]
  rfl

private theorem evalArithTimeM_time {α : Type}
    (p : Cslib.FreeM (Cslib.Query.ArithQuery ℂ) α) :
    (evalArithTimeM p).time = p.countQueries Cslib.Query.ArithQuery.honest :=
  rfl

/-- Multiply two complex polynomials with degree bounds `d₁, d₂` via radix-2 FFT. -/
private noncomputable def polyMulFFT (p q : Polynomial ℂ) (d₁ d₂ : ℕ) : TimeM ℕ (Polynomial ℂ) :=
  if d₁ + d₂ = 0 then
    ⟨Polynomial.C (p.coeff 0 * q.coeff 0), 1⟩
  else
    let k := Nat.log 2 (d₁ + d₂)
    do
      let res ← evalArithTimeM
        (Cslib.Query.fftMul k (rootOfUnity k) (invTwoPowSucc k)
          (fun i : Fin (2 ^ (k + 1)) => p.coeff i)
          (fun i : Fin (2 ^ (k + 1)) => q.coeff i))
      TimeM.tick (2 ^ (k + 1))
      return ∑ i : Fin (2 ^ (k + 1)), Polynomial.monomial i (res i)

private theorem polyMulFFT_ret {p q : Polynomial ℂ} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (polyMulFFT p q d₁ d₂).ret = p * q := by
  unfold polyMulFFT
  split_ifs with h0
  · have hp0 : p.natDegree = 0 := by omega
    have hq0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.eq_C_of_natDegree_eq_zero hq0]
    simp [Polynomial.C_mul]
  · simp only [TimeM.ret_bind, TimeM.ret_pure, evalArithTimeM_ret]
    set k := Nat.log 2 (d₁ + d₂)
    have hlt : p.natDegree + q.natDegree < 2 ^ (k + 1) := by
      have hlog : d₁ + d₂ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two (d₁ + d₂)
      omega
    exact Cslib.Query.eval_fftMul_eq_mul (rootOfUnity_pow_eq_neg_one k)
      (invTwoPowSucc_mul_eq_one k) hlt

private theorem polyMulFFT_time_le (p q : Polynomial ℂ) (d₁ d₂ : ℕ) (hpos : 1 ≤ d₁ + d₂) :
    (polyMulFFT p q d₁ d₂).time ≤ 16 * (d₁ + d₂) * (Nat.log 2 (d₁ + d₂) + 1) := by
  unfold polyMulFFT
  have hne : d₁ + d₂ ≠ 0 := by omega
  simp only [hne, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
    evalArithTimeM_time]
  set S := d₁ + d₂
  set k := Nat.log 2 S
  have hfft := Cslib.Query.countQueries_fftMul_le Cslib.Query.ArithQuery.honest k
    (rootOfUnity k) (invTwoPowSucc k)
    (fun i : Fin (2 ^ (k + 1)) => p.coeff i)
    (fun i : Fin (2 ^ (k + 1)) => q.coeff i)
  rw [Nat.log_pow one_lt_two] at hfft
  have hpow_le : 2 ^ k ≤ S := Nat.pow_log_le_self 2 hne
  have h2pow : 2 ^ (k + 1) ≤ 2 * S := by
    rw [pow_succ']
    omega
  calc (Cslib.Query.fftMul k (rootOfUnity k) (invTwoPowSucc k) _ _).countQueries
        Cslib.Query.ArithQuery.honest + 2 ^ (k + 1)
      ≤ 7 * 2 ^ (k + 1) * (k + 1) + 2 ^ (k + 1) := Nat.add_le_add_right hfft _
    _ ≤ 7 * (2 * S) * (k + 1) + (2 * S) * (k + 1) := by
        have h1 : 7 * 2 ^ (k + 1) * (k + 1) ≤ 7 * (2 * S) * (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2pow)
        have h2 : 2 ^ (k + 1) ≤ (2 * S) * (k + 1) :=
          h2pow.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
        omega
    _ = 16 * S * (k + 1) := by ring

/-- The subset-sum generating polynomial `∏_{d ∈ ds} (1 + X ^ d)` over `ℂ`. -/
private noncomputable def subsetSumPolySpec (ds : List ℕ) : Polynomial ℂ :=
  (ds.map fun d => (1 : Polynomial ℂ) + Polynomial.X ^ d).prod

private theorem natDegree_subsetSumPolySpec_le (ds : List ℕ) :
    (subsetSumPolySpec ds).natDegree ≤ ds.sum := by
  induction ds with
  | nil => simp [subsetSumPolySpec]
  | cons d ds ih =>
    simp only [subsetSumPolySpec, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    have hdeg1 : ((1 : Polynomial ℂ) + Polynomial.X ^ d).natDegree ≤ d := by
      calc ((1 : Polynomial ℂ) + Polynomial.X ^ d).natDegree
          ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.X ^ d : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ d := by simp
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg1 ih)

private theorem coeff_subsetSumPolySpec_eq_natCast (ds : List ℕ) (t : ℕ) :
    ∃ k : ℕ, (subsetSumPolySpec ds).coeff t = (k : ℂ) ∧
      (0 < k ↔ ∃ s ≤ (ds : Multiset ℕ), s.sum = t) := by
  induction ds generalizing t with
  | nil =>
    simp only [subsetSumPolySpec, List.map_nil, List.prod_nil, Polynomial.coeff_one]
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.one_pos, true_iff]
      exact ⟨0, le_rfl, rfl⟩
    · refine ⟨0, by simp [ht], ?_⟩
      simp only [lt_self_iff_false, false_iff, not_exists, not_and]
      intro s hs
      have hs0 : s = 0 := Multiset.le_zero.mp hs
      subst hs0
      exact Ne.symm ht
  | cons d ds ih =>
    have hmul : (subsetSumPolySpec (d :: ds)).coeff t =
        (subsetSumPolySpec ds).coeff t +
          if d ≤ t then (subsetSumPolySpec ds).coeff (t - d) else 0 := by
      simp only [subsetSumPolySpec, List.map_cons, List.prod_cons]
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    rw [hmul]
    obtain ⟨k₁, hk₁, hiff₁⟩ := ih t
    by_cases hdt : d ≤ t
    · obtain ⟨k₂, hk₂, hiff₂⟩ := ih (t - d)
      refine ⟨k₁ + k₂, by simp [hdt, hk₁, hk₂], ?_⟩
      constructor
      · intro hpos
        rcases (show 0 < k₁ ∨ 0 < k₂ by omega) with h1 | h2
        · obtain ⟨s, hs, hsum⟩ := hiff₁.mp h1
          exact ⟨s, hs.trans (Multiset.le_cons_self _ _), hsum⟩
        · obtain ⟨s, hs, hsum⟩ := hiff₂.mp h2
          refine ⟨d ::ₘ s, Multiset.cons_le_cons d hs, ?_⟩
          rw [Multiset.sum_cons, hsum]
          omega
      · rintro ⟨s, hs, hsum⟩
        change s ≤ d ::ₘ (ds : Multiset ℕ) at hs
        by_cases hd : d ∈ s
        · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hd
          have hs' : s' ≤ (ds : Multiset ℕ) := (Multiset.cons_le_cons_iff d).mp hs
          rw [Multiset.sum_cons] at hsum
          have hk2 : 0 < k₂ := hiff₂.mpr ⟨s', hs', by omega⟩
          omega
        · have hs' : s ≤ (ds : Multiset ℕ) := by
            rw [Multiset.le_iff_count] at hs ⊢
            intro a
            by_cases ha : a = d
            · subst ha
              simp [Multiset.count_eq_zero.mpr hd]
            · have := hs a
              rwa [Multiset.count_cons_of_ne ha] at this
          have hk1 : 0 < k₁ := hiff₁.mpr ⟨s, hs', hsum⟩
          omega
    · refine ⟨k₁, by simp [hdt, hk₁], ?_⟩
      rw [hiff₁]
      constructor
      · rintro ⟨s, hs, hsum⟩
        exact ⟨s, hs.trans (Multiset.le_cons_self _ _), hsum⟩
      · rintro ⟨s, hs, hsum⟩
        change s ≤ d ::ₘ (ds : Multiset ℕ) at hs
        have hd : d ∉ s := by
          intro hmem
          have hle : d ≤ s.sum := Multiset.le_sum_of_mem hmem
          omega
        have hs' : s ≤ (ds : Multiset ℕ) := by
          rw [Multiset.le_iff_count] at hs ⊢
          intro a
          by_cases ha : a = d
          · subst ha
            simp [Multiset.count_eq_zero.mpr hd]
          · have := hs a
            rwa [Multiset.count_cons_of_ne ha] at this
        exact ⟨s, hs', hsum⟩

private theorem coeff_subsetSumPolySpec_ne_zero_iff (ds : List ℕ) (t : ℕ) :
    (subsetSumPolySpec ds).coeff t ≠ 0 ↔
      (⟨ds, t⟩ : Cslib.Complexity.SubsetSumInstance) ∈ Cslib.Complexity.SubsetSum := by
  rw [Cslib.Complexity.mem_SubsetSum]
  obtain ⟨k, hk, hiff⟩ := coeff_subsetSumPolySpec_eq_natCast ds t
  rw [hk, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
  exact hiff

/-- Divide-and-conquer FFT computation of `∏_{d ∈ ds} (1 + X ^ d)`. -/
private noncomputable def subsetSumProdPoly (ds : List ℕ) : TimeM ℕ (Polynomial ℂ) :=
  match ds with
  | [] => ⟨1, 1⟩
  | [d] => ⟨1 + Polynomial.X ^ d, d + 1⟩
  | a :: b :: rest =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    let l := xs.take mid
    let r := xs.drop mid
    do
      let p ← subsetSumProdPoly l
      let q ← subsetSumProdPoly r
      polyMulFFT p q l.sum r.sum
termination_by ds.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

private theorem subsetSumProdPoly_ret (ds : List ℕ) :
    (subsetSumProdPoly ds).ret = subsetSumPolySpec ds := by
  fun_induction subsetSumProdPoly ds with
  | case1 => simp [subsetSumPolySpec]
  | case2 d => simp [subsetSumPolySpec]
  | case3 a b rest xs mid l r ihL ihR =>
    simp only [TimeM.ret_bind]
    rw [polyMulFFT_ret (ihL ▸ natDegree_subsetSumPolySpec_le l)
      (ihR ▸ natDegree_subsetSumPolySpec_le r), ihL, ihR]
    have hsplit : l ++ r = xs := List.take_append_drop mid xs
    simp only [subsetSumPolySpec]
    rw [← List.prod_append, ← List.map_append, hsplit]

private theorem subsetSumProdPoly_time_le (ds : List ℕ) (hne : ds ≠ [])
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    (subsetSumProdPoly ds).time ≤
      16 * ds.sum * (Nat.log 2 ds.sum + 1) * (Nat.clog 2 ds.length + 1) := by
  fun_induction subsetSumProdPoly ds with
  | case1 => exact False.elim (hne rfl)
  | case2 d =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_singleton, Nat.clog_one_right,
      zero_add, mul_one]
    have h1 : 1 ≤ Nat.log 2 d + 1 := Nat.succ_pos _
    have h2 : 16 * d ≤ 16 * d * (Nat.log 2 d + 1) := Nat.le_mul_of_pos_right _ h1
    omega
  | case3 a b rest xs mid l r ihL ihR =>
    have hlen : 2 ≤ xs.length := by simp [xs]
    have hll : l.length = xs.length / 2 := by
      simp only [l, mid, List.length_take]
      omega
    have hrl : r.length = xs.length - xs.length / 2 := by
      simp only [r, mid, List.length_drop]
    have hl_ne : l ≠ [] := by
      intro h; simp [h] at hll; omega
    have hr_ne : r ≠ [] := by
      intro h; simp [h] at hrl; omega
    have hsplit : l ++ r = xs := List.take_append_drop mid xs
    have hl_pos : ∀ d ∈ l, 1 ≤ d := fun d hd =>
      hpos d (show d ∈ xs by rw [← hsplit]; exact List.mem_append_left r hd)
    have hr_pos : ∀ d ∈ r, 1 ≤ d := fun d hd =>
      hpos d (show d ∈ xs by rw [← hsplit]; exact List.mem_append_right l hd)
    have hsum : l.sum + r.sum = xs.sum := by
      rw [← List.sum_append, hsplit]
    have hSpos : 1 ≤ l.sum + r.sum := by
      have ha : 1 ≤ a := hpos a List.mem_cons_self
      rw [hsum]
      simp only [xs, List.sum_cons]
      omega
    have hihL := ihL hl_ne hl_pos
    have hihR := ihR hr_ne hr_pos
    have hmul := polyMulFFT_time_le (subsetSumProdPoly l).ret (subsetSumProdPoly r).ret
      l.sum r.sum hSpos
    have hlogL : Nat.log 2 l.sum ≤ Nat.log 2 xs.sum := Nat.log_mono_right (by omega)
    have hlogR : Nat.log 2 r.sum ≤ Nat.log 2 xs.sum := Nat.log_mono_right (by omega)
    have hclog_pos : 1 ≤ Nat.clog 2 xs.length := by
      have : 0 < Nat.clog 2 xs.length :=
        Nat.clog_pos one_lt_two (by omega : 1 < xs.length)
      omega
    have hclogL : Nat.clog 2 l.length + 1 ≤ Nat.clog 2 xs.length := by
      rw [hll]
      have h := Cslib.Algorithms.Lean.TimeM.clog2_floor_half_le xs.length
      omega
    have hclogR : Nat.clog 2 r.length + 1 ≤ Nat.clog 2 xs.length := by
      have hr_le : r.length ≤ (xs.length + 1) / 2 := by omega
      have h1 : Nat.clog 2 r.length ≤ Nat.clog 2 ((xs.length + 1) / 2) :=
        Nat.clog_mono_right 2 hr_le
      have h2 := Cslib.Algorithms.Lean.TimeM.clog2_half_le xs.length
      omega
    simp only [TimeM.time_bind]
    have hL_bound : (subsetSumProdPoly l).time ≤
        16 * l.sum * (Nat.log 2 xs.sum + 1) * Nat.clog 2 xs.length :=
      hihL.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlogL 1)) hclogL)
    have hR_bound : (subsetSumProdPoly r).time ≤
        16 * r.sum * (Nat.log 2 xs.sum + 1) * Nat.clog 2 xs.length :=
      hihR.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlogR 1)) hclogR)
    rw [hsum] at hmul
    calc (subsetSumProdPoly l).time + ((subsetSumProdPoly r).time +
          (polyMulFFT (subsetSumProdPoly l).ret (subsetSumProdPoly r).ret l.sum r.sum).time)
        ≤ 16 * l.sum * (Nat.log 2 xs.sum + 1) * Nat.clog 2 xs.length +
          (16 * r.sum * (Nat.log 2 xs.sum + 1) * Nat.clog 2 xs.length +
          16 * xs.sum * (Nat.log 2 xs.sum + 1)) := by omega
      _ = 16 * (l.sum + r.sum) * (Nat.log 2 xs.sum + 1) * Nat.clog 2 xs.length +
          16 * xs.sum * (Nat.log 2 xs.sum + 1) := by ring
      _ = 16 * xs.sum * (Nat.log 2 xs.sum + 1) * (Nat.clog 2 xs.length + 1) := by
          rw [hsum]; ring

private theorem clog2_le_log2_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  exact le_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)

private theorem sum_filter_ne_zero (s : Multiset ℕ) : (s.filter (· ≠ 0)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons, Multiset.sum_cons]
    by_cases ha : a = 0
    · subst ha
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, ih]
    · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, Multiset.sum_add,
        Multiset.sum_singleton]
      exact congrArg (a + ·) ih

private theorem mem_subsetSum_filter_ne_zero (ds : List ℕ) (t : ℕ) :
    (⟨ds.filter (· ≠ 0), t⟩ : Cslib.Complexity.SubsetSumInstance) ∈ Cslib.Complexity.SubsetSum ↔
      (⟨ds, t⟩ : Cslib.Complexity.SubsetSumInstance) ∈ Cslib.Complexity.SubsetSum := by
  simp only [Cslib.Complexity.mem_SubsetSum]
  constructor
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s, hs.trans ?_, hsum⟩
    exact Multiset.coe_le.mpr (List.filter_sublist).subperm
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s.filter (· ≠ 0), ?_, ?_⟩
    · have hflt : ((ds.filter (· ≠ 0) : List ℕ) : Multiset ℕ) =
          (ds : Multiset ℕ).filter (· ≠ 0) := by
        simp [Multiset.filter_coe]
      rw [hflt]
      exact Multiset.filter_le_filter _ hs
    · rw [sum_filter_ne_zero, hsum]

/-- Unconditional `O(n log² n)` FFT-based decider for `Cslib.Complexity.SubsetSum` on nonnegative
integer lists with total sum `≤ n`. -/
noncomputable def subsetSumDecideFFT (ds : List ℕ) (t : ℕ) : TimeM ℕ Bool := do
  TimeM.tick (ds.length + 1)
  let pos := ds.filter (· ≠ 0)
  let poly ← subsetSumProdPoly pos
  TimeM.tick 1
  return decide (poly.coeff t ≠ 0)

/-- Correctness of `subsetSumDecideFFT`. -/
theorem subsetSumDecideFFT_ret (ds : List ℕ) (t : ℕ) :
    (subsetSumDecideFFT ds t).ret = true ↔
      (⟨ds, t⟩ : Cslib.Complexity.SubsetSumInstance) ∈ Cslib.Complexity.SubsetSum := by
  simp only [subsetSumDecideFFT, TimeM.ret_bind, TimeM.ret_pure, subsetSumProdPoly_ret,
    decide_eq_true_eq]
  exact (coeff_subsetSumPolySpec_ne_zero_iff _ t).trans (mem_subsetSum_filter_ne_zero ds t)

private theorem length_le_sum_of_pos (l : List ℕ) (h : ∀ d ∈ l, 1 ≤ d) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 1 ≤ a := h a List.mem_cons_self
    have hl := ih fun d hd => h d (List.mem_cons_of_mem a hd)
    simp only [List.length_cons, List.sum_cons]
    omega

/-- `O(n log² n)` time bound for `subsetSumDecideFFT` when `ds.length ≤ n` and `ds.sum ≤ n`. -/
theorem subsetSumDecideFFT_time_le {ds : List ℕ} {n : ℕ} (hlen : ds.length ≤ n)
    (hsum : ds.sum ≤ n) (t : ℕ) :
    (subsetSumDecideFFT ds t).time ≤ 33 * n * (Nat.log 2 n + 1) ^ 2 + 3 := by
  set pos := ds.filter (· ≠ 0)
  have htime_eq : (subsetSumDecideFFT ds t).time =
      ds.length + 1 + ((subsetSumProdPoly pos).time + 1) := by
    simp [subsetSumDecideFFT, pos]
  rw [htime_eq]
  have hpos_all : ∀ d ∈ pos, 1 ≤ d := by
    intro d hd
    have hne : d ≠ 0 := of_decide_eq_true (List.mem_filter.mp hd).2
    omega
  have hpos_sum : pos.sum ≤ n :=
    (List.Sublist.sum_le_sum (List.filter_sublist) (fun _ _ => Nat.zero_le _)).trans hsum
  have hpos_len : pos.length ≤ n := (length_le_sum_of_pos pos hpos_all).trans hpos_sum
  have h1 : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have h2 : n ≤ n * (Nat.log 2 n + 1) ^ 2 := Nat.le_mul_of_pos_right n h1
  have h33 : 33 * n * (Nat.log 2 n + 1) ^ 2 =
      n * (Nat.log 2 n + 1) ^ 2 + 32 * n * (Nat.log 2 n + 1) ^ 2 := by ring
  by_cases hne : pos = []
  · rw [hne]
    simp only [subsetSumProdPoly]
    omega
  · have hbound := subsetSumProdPoly_time_le pos hne hpos_all
    have hlogS : Nat.log 2 pos.sum ≤ Nat.log 2 n := Nat.log_mono_right hpos_sum
    have hclogM : Nat.clog 2 pos.length ≤ Nat.log 2 n + 1 := by
      have h1' : Nat.clog 2 pos.length ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hpos_len
      have h2' : Nat.clog 2 n ≤ Nat.log 2 n + 1 := clog2_le_log2_add_one n
      omega
    have hpoly_le : (subsetSumProdPoly pos).time ≤
        16 * n * (Nat.log 2 n + 1) * (Nat.log 2 n + 2) :=
      hbound.trans (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hpos_sum) (Nat.add_le_add_right hlogS 1))
        (by omega))
    have hsq : Nat.log 2 n + 2 ≤ 2 * (Nat.log 2 n + 1) := by omega
    have h1' : 16 * n * (Nat.log 2 n + 1) * (Nat.log 2 n + 2) ≤
        32 * n * (Nat.log 2 n + 1) ^ 2 := by
      calc 16 * n * (Nat.log 2 n + 1) * (Nat.log 2 n + 2)
          ≤ 16 * n * (Nat.log 2 n + 1) * (2 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left _ hsq
        _ = 32 * n * (Nat.log 2 n + 1) ^ 2 := by ring
    omega

end SubsetSumFFT

/-! ### Part 2: Avis's linear-time reduction of `T_{>λ}` feasibility to Subset Sum -/

section AvisReduction

variable {V : Type*}

/-- Choice-sum predicate on a list of bipartition pairs `(a_j, b_j)`: `c` can be written as a sum
choosing either `a_j` or `b_j` from each component. -/
private def IsPairChoiceSum : List (ℕ × ℕ) → ℕ → Prop
  | [], c => c = 0
  | (a, b) :: rest, c =>
    (a ≤ c ∧ IsPairChoiceSum rest (c - a)) ∨ (b ≤ c ∧ IsPairChoiceSum rest (c - b))

private theorem isPairChoiceSum_append {l₁ l₂ : List (ℕ × ℕ)} {c : ℕ} :
    IsPairChoiceSum (l₁ ++ l₂) c ↔
      ∃ c₁ c₂, c₁ + c₂ = c ∧ IsPairChoiceSum l₁ c₁ ∧ IsPairChoiceSum l₂ c₂ := by
  induction l₁ generalizing c with
  | nil =>
    simp only [List.nil_append, IsPairChoiceSum]
    constructor
    · intro h; exact ⟨0, c, Nat.zero_add c, rfl, h⟩
    · rintro ⟨c₁, c₂, hsum, rfl, h2⟩; rw [Nat.zero_add] at hsum; exact hsum ▸ h2
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, IsPairChoiceSum, ih]
    constructor
    · rintro (⟨ha, c₁, c₂, hsum, h1, h2⟩ | ⟨hb, c₁, c₂, hsum, h1, h2⟩)
      · exact ⟨c₁ + a, c₂, by omega, Or.inl ⟨by omega, by simpa using h1⟩, h2⟩
      · exact ⟨c₁ + b, c₂, by omega, Or.inr ⟨by omega, by simpa using h1⟩, h2⟩
    · rintro ⟨c₁, c₂, hsum, (⟨ha, h1⟩ | ⟨hb, h1⟩), h2⟩
      · exact Or.inl ⟨by omega, c₁ - a, c₂, by omega, h1, h2⟩
      · exact Or.inr ⟨by omega, c₁ - b, c₂, by omega, h1, h2⟩

/-- Translating choice sums of `(a_j, b_j)` into `Cslib.Complexity.SubsetSum` via
`base = ∑ min(a_j, b_j)` and `diffs = [max(a_j, b_j) - min(a_j, b_j)]`. -/
private theorem isPairChoiceSum_iff_subsetSum (l : List (ℕ × ℕ)) (c : ℕ) :
    IsPairChoiceSum l c ↔
      (l.map fun p => min p.1 p.2).sum ≤ c ∧
        (⟨l.map fun p => max p.1 p.2 - min p.1 p.2,
          c - (l.map fun p => min p.1 p.2).sum⟩ : Cslib.Complexity.SubsetSumInstance) ∈
            Cslib.Complexity.SubsetSum := by
  simp only [Cslib.Complexity.mem_SubsetSum]
  induction l generalizing c with
  | nil =>
    simp only [IsPairChoiceSum, List.map_nil, List.sum_nil, Nat.zero_le, Nat.sub_zero, true_and,
      Multiset.coe_nil]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, rfl⟩
    · rintro ⟨s, hs, hsum⟩
      rw [Multiset.le_zero.mp hs] at hsum
      exact hsum.symm
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [IsPairChoiceSum, List.map_cons, List.sum_cons, ih]
    set m := min a b
    set M := max a b
    set B := (rest.map fun q => min q.1 q.2).sum
    set D : Multiset ℕ := ↑(rest.map fun q => max q.1 q.2 - min q.1 q.2)
    have hcase : (a = m ∧ b = M) ∨ (b = m ∧ a = M) := by
      rcases le_total a b with h | h
      · exact Or.inl ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
      · exact Or.inr ⟨(min_eq_right h).symm, (max_eq_left h).symm⟩
    have hmM : m ≤ M := min_le_max
    change ((a ≤ c ∧ B ≤ c - a ∧ ∃ s ≤ D, s.sum = c - a - B) ∨
        (b ≤ c ∧ B ≤ c - b ∧ ∃ s ≤ D, s.sum = c - b - B)) ↔
      m + B ≤ c ∧ ∃ s ≤ (M - m) ::ₘ D, s.sum = c - (m + B)
    constructor
    · rintro (⟨ha, hB, s, hs, hsum⟩ | ⟨hb, hB, s, hs, hsum⟩)
      · rcases hcase with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
        · refine ⟨by omega, s, hs.trans (Multiset.le_cons_self _ _), ?_⟩
          omega
        · refine ⟨by omega, (M - m) ::ₘ s, Multiset.cons_le_cons _ hs, ?_⟩
          rw [Multiset.sum_cons]
          omega
      · rcases hcase with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
        · refine ⟨by omega, (M - m) ::ₘ s, Multiset.cons_le_cons _ hs, ?_⟩
          rw [Multiset.sum_cons]
          omega
        · refine ⟨by omega, s, hs.trans (Multiset.le_cons_self _ _), ?_⟩
          omega
    · rintro ⟨hge, s, hs, hsum⟩
      by_cases hmem : M - m ∈ s
      · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hmem
        have hs' : s' ≤ D := (Multiset.cons_le_cons_iff _).mp hs
        rw [Multiset.sum_cons] at hsum
        rcases hcase with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
        · exact Or.inr ⟨by omega, by omega, s', hs', by omega⟩
        · exact Or.inl ⟨by omega, by omega, s', hs', by omega⟩
      · have hs' : s ≤ D := by
          rw [Multiset.le_iff_count] at hs ⊢
          intro x
          by_cases hx : x = M - m
          · subst hx
            simp [Multiset.count_eq_zero.mpr hmem]
          · have := hs x
            rwa [Multiset.count_cons_of_ne hx] at this
        rcases hcase with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
        · exact Or.inl ⟨by omega, by omega, s, hs', by omega⟩
        · exact Or.inr ⟨by omega, by omega, s, hs', by omega⟩

/-- Bottom-up `O(n)` pass over a rooted tree computing the `(χ=false, χ=true)` bipartition sizes
of the root's connected component in `T_{>λ}` and all detached sub-components. -/
private noncomputable def forestCompCountsAux (w : Sym2 V → ℝ) (lam : ℝ) :
    RootedTree V → Bool → TimeM ℕ ((ℕ × ℕ) × List (ℕ × ℕ))
  | .node _ [], b => do
    TimeM.tick 1
    return (if b = false then (1, 0) else (0, 1), [])
  | .node r (child :: cs), b => do
    let ((ra, rb), rdone) ← forestCompCountsAux w lam (.node r cs) b
    let ((ca, cb), cdone) ← forestCompCountsAux w lam child (!b)
    TimeM.tick 1
    if lam < w s(r, child.root) then
      return ((ra + ca, rb + cb), cdone ++ rdone)
    else
      return ((ra, rb), (ca, cb) :: (cdone ++ rdone))

/-- All `(a_j, b_j)` component bipartition pairs of `T_{>λ}`. -/
private noncomputable def forestCompCounts (w : Sym2 V → ℝ) (lam : ℝ) (t : RootedTree V) :
    TimeM ℕ (List (ℕ × ℕ)) := do
  let (rootComp, rest) ← forestCompCountsAux w lam t false
  return rootComp :: rest

/-- Sum of `a + b` over all pairs in `l`. -/
private def pairTotal (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun p => p.1 + p.2).sum

private theorem forestCompCountsAux_stats (w : Sym2 V → ℝ) (lam : ℝ) :
    ∀ (t : RootedTree V) (b : Bool),
      (forestCompCountsAux w lam t b).time = 2 * t.size - 1 ∧
      (forestCompCountsAux w lam t b).ret.1.1 + (forestCompCountsAux w lam t b).ret.1.2 +
        pairTotal (forestCompCountsAux w lam t b).ret.2 = t.size ∧
      (forestCompCountsAux w lam t b).ret.2.length + 1 ≤ t.size
  | .node _ [], b => by
    cases b <;> simp [forestCompCountsAux, pairTotal]
  | .node r (child :: cs), b => by
    obtain ⟨htR, hsR, hlR⟩ := forestCompCountsAux_stats w lam (.node r cs) b
    obtain ⟨htC, hsC, hlC⟩ := forestCompCountsAux_stats w lam child (!b)
    dsimp only [pairTotal] at hsR hsC
    have hsz : (RootedTree.node r (child :: cs)).size =
        (RootedTree.node r cs).size + child.size := by
      simp only [RootedTree.size_node, List.map_cons, List.sum_cons]
      omega
    have h1R : 1 ≤ (RootedTree.node r cs).size := RootedTree.one_le_size _
    have h1C : 1 ≤ child.size := child.one_le_size
    have hstep : forestCompCountsAux w lam (.node r (child :: cs)) b = (do
        let ((ra, rb), rdone) ← forestCompCountsAux w lam (.node r cs) b
        let ((ca, cb), cdone) ← forestCompCountsAux w lam child (!b)
        TimeM.tick 1
        if lam < w s(r, child.root) then
          return ((ra + ca, rb + cb), cdone ++ rdone)
        else
          return ((ra, rb), (ca, cb) :: (cdone ++ rdone))) := by rw [forestCompCountsAux]
    rw [hstep, hsz]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    rcases hR : (forestCompCountsAux w lam (.node r cs) b).ret with ⟨⟨ra, rb⟩, rdone⟩
    rcases hC : (forestCompCountsAux w lam child (!b)).ret with ⟨⟨ca, cb⟩, cdone⟩
    rw [hR] at hsR hlR
    rw [hC] at hsC hlC
    dsimp only at hsR hlR hsC hlC
    split_ifs with hgt
    · simp only [TimeM.time_pure, TimeM.ret_pure, add_zero, pairTotal, List.map_append,
        List.sum_append, List.length_append]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [TimeM.time_pure, TimeM.ret_pure, add_zero, pairTotal, List.map_cons,
        List.sum_cons, List.map_append, List.sum_append, List.length_cons, List.length_append]
      exact ⟨by omega, by omega, by omega⟩

/-- Existence of a valid `T_{>λ}`-coloring on the subtree `t` with root color `b₀` and exactly `c`
vertices colored `false`. -/
private def HasSubtreeColoring (t : RootedTree V) (w : Sym2 V → ℝ) (lam : ℝ)
    (b₀ : Bool) (c : ℕ) : Prop :=
  ∃ φ : V → Bool,
    φ t.root = b₀ ∧
    (∀ u v, (u, v) ∈ t.edges → lam < w s(u, v) → φ u ≠ φ v) ∧
    (t.vertices.filter fun v => φ v = false).length = c

private theorem list_filter_eq_of_eqOn {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, h a List.mem_cons_self]
    rw [ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem forestCompCountsAux_correct (w : Sym2 V → ℝ) (lam : ℝ) :
    ∀ (t : RootedTree V) (_ : t.vertices.Nodup) (b b₀ : Bool) (c : ℕ),
      let res := (forestCompCountsAux w lam t b).ret
      HasSubtreeColoring t w lam b₀ c ↔
        let s := if b₀ = b then res.1.1 else res.1.2
        s ≤ c ∧ IsPairChoiceSum res.2 (c - s)
  | .node r [], _, b, b₀, c => by
    simp only [forestCompCountsAux, TimeM.ret_bind, TimeM.ret_pure, HasSubtreeColoring,
      RootedTree.root_node, RootedTree.edges_node, RootedTree.vertices_node, List.flatMap_nil,
      List.map_nil, List.append_nil, IsPairChoiceSum]
    cases b <;> cases b₀ <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      List.filter_cons, List.filter_nil]
    · constructor
      · rintro ⟨φ, hφ, _, hlen⟩
        simp [hφ] at hlen
        omega
      · intro h
        exact ⟨fun _ => false, rfl, fun _ _ h => absurd h List.not_mem_nil, by simp; omega⟩
    · constructor
      · rintro ⟨φ, hφ, _, hlen⟩
        simp [hφ] at hlen
        omega
      · intro h
        exact ⟨fun _ => true, rfl, fun _ _ h => absurd h List.not_mem_nil, by simp; omega⟩
    · constructor
      · rintro ⟨φ, hφ, _, hlen⟩
        simp [hφ] at hlen
        omega
      · intro h
        exact ⟨fun _ => false, rfl, fun _ _ h => absurd h List.not_mem_nil, by simp; omega⟩
    · constructor
      · rintro ⟨φ, hφ, _, hlen⟩
        simp [hφ] at hlen
        omega
      · intro h
        exact ⟨fun _ => true, rfl, fun _ _ h => absurd h List.not_mem_nil, by simp; omega⟩
  | .node r (child :: cs), hnd, b, b₀, c => by
    classical
    obtain ⟨hroot_not, hchild_nds, hpw⟩ := RootedTree.nodup_node_spec hnd
    have hndC : child.vertices.Nodup := hchild_nds child List.mem_cons_self
    have hndR : (RootedTree.node r cs).vertices.Nodup := by
      simp only [RootedTree.vertices_node, List.nodup_cons, List.mem_flatMap, not_exists,
        not_and] at hnd ⊢
      refine ⟨fun c' hc' => hnd.1 c' (List.mem_cons_of_mem _ hc'), ?_⟩
      rw [List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.2.1
    have hdisj : ∀ v, v ∈ child.vertices → v ∉ (RootedTree.node r cs).vertices := by
      intro v hvC hvR
      rw [RootedTree.mem_vertices_node] at hvR
      rcases hvR with rfl | ⟨c', hc', hvc'⟩
      · exact hroot_not child List.mem_cons_self hvC
      · exact (List.pairwise_cons.mp hpw).1 c' hc' v hvC hvc'
    have ihR := forestCompCountsAux_correct w lam (.node r cs) hndR b
    have ihC := forestCompCountsAux_correct w lam child hndC (!b)
    -- Decompose `HasSubtreeColoring (.node r (child :: cs))` into `(.node r cs)` + `child`.
    have hdecomp : HasSubtreeColoring (.node r (child :: cs)) w lam b₀ c ↔
        ∃ (g : Bool) (c₁ c₂ : ℕ), c₁ + c₂ = c ∧
          (lam < w s(r, child.root) → b₀ ≠ g) ∧
          HasSubtreeColoring (.node r cs) w lam b₀ c₁ ∧
          HasSubtreeColoring child w lam g c₂ := by
      constructor
      · rintro ⟨φ, hφr, hedges, hcard⟩
        refine ⟨φ child.root,
          ((RootedTree.node r cs).vertices.filter fun v => φ v = false).length,
          (child.vertices.filter fun v => φ v = false).length, ?_, ?_, ?_, ?_⟩
        · simp only [RootedTree.vertices_node, List.flatMap_cons, List.filter_cons,
            List.filter_append] at hcard ⊢
          rcases Bool.eq_false_or_eq_true (φ r) with h | h <;> (simp [h] at hcard ⊢; omega)
        · intro hgt
          rw [← hφr]
          exact hedges r child.root
            (RootedTree.mem_edges_node.mpr (.inl ⟨child, List.mem_cons_self, rfl⟩)) hgt
        · refine ⟨φ, hφr, fun u v huv hgt => hedges u v ?_ hgt, rfl⟩
          rw [RootedTree.mem_edges_node] at huv ⊢
          rcases huv with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
          · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hpair⟩
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hce⟩
        · refine ⟨φ, rfl, fun u v huv hgt => hedges u v ?_ hgt, rfl⟩
          exact RootedTree.mem_edges_node.mpr (.inr ⟨child, List.mem_cons_self, huv⟩)
      · rintro ⟨g, c₁, c₂, hsum, hedge_rc, ⟨φ₁, hφ₁r, hE₁, hC₁⟩, ⟨φ₂, hφ₂c, hE₂, hC₂⟩⟩
        let φ : V → Bool := fun v => if v ∈ child.vertices then φ₂ v else φ₁ v
        have hφ_on_C : ∀ v ∈ child.vertices, φ v = φ₂ v := fun v hv => by simp [φ, hv]
        have hφ_on_R : ∀ v ∈ (RootedTree.node r cs).vertices, φ v = φ₁ v := fun v hv => by
          have hnc : v ∉ child.vertices := fun hvC => hdisj v hvC hv
          simp [φ, hnc]
        refine ⟨φ, ?_, ?_, ?_⟩
        · rw [RootedTree.root_node, hφ_on_R r (RootedTree.root_mem_vertices _)]
          exact hφ₁r
        · intro u v huv hgt
          rw [RootedTree.mem_edges_node] at huv
          rcases huv with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
          · have hu : u = r := (Prod.mk.inj hpair).1
            have hv : v = c'.root := (Prod.mk.inj hpair).2
            rw [hu, hv] at hgt ⊢
            rcases List.mem_cons.mp hc' with hc'_eq | hc'
            · rw [hc'_eq] at hgt ⊢
              rw [hφ_on_R r (RootedTree.root_mem_vertices _),
                hφ_on_C child.root child.root_mem_vertices]
              have hr1 : φ₁ r = b₀ := hφ₁r
              rw [hr1, hφ₂c]
              exact hedge_rc hgt
            · rw [hφ_on_R r (RootedTree.root_mem_vertices _),
                hφ_on_R c'.root (RootedTree.mem_vertices_node.mpr
                  (.inr ⟨c', hc', c'.root_mem_vertices⟩))]
              exact hE₁ r c'.root (RootedTree.mem_edges_node.mpr (.inl ⟨c', hc', rfl⟩)) hgt
          · rcases List.mem_cons.mp hc' with hc'_eq | hc'
            · rw [hc'_eq] at hce
              obtain ⟨hu, hv⟩ := RootedTree.mem_vertices_of_mem_edges hce
              rw [hφ_on_C u hu, hφ_on_C v hv]
              exact hE₂ u v hce hgt
            · obtain ⟨hu, hv⟩ := RootedTree.mem_vertices_of_mem_edges hce
              rw [hφ_on_R u (RootedTree.mem_vertices_node.mpr (.inr ⟨c', hc', hu⟩)),
                hφ_on_R v (RootedTree.mem_vertices_node.mpr (.inr ⟨c', hc', hv⟩))]
              exact hE₁ u v (RootedTree.mem_edges_node.mpr (.inr ⟨c', hc', hce⟩)) hgt
        · have hfltR : ((RootedTree.node r cs).vertices.filter fun v => φ v = false) =
              ((RootedTree.node r cs).vertices.filter fun v => φ₁ v = false) :=
            list_filter_eq_of_eqOn _ fun v hv => by simp [hφ_on_R v hv]
          have hfltC : (child.vertices.filter fun v => φ v = false) =
              (child.vertices.filter fun v => φ₂ v = false) :=
            list_filter_eq_of_eqOn _ fun v hv => by simp [hφ_on_C v hv]
          have hlen_split : ((RootedTree.node r (child :: cs)).vertices.filter
              fun v => φ v = false).length =
              ((RootedTree.node r cs).vertices.filter fun v => φ v = false).length +
              (child.vertices.filter fun v => φ v = false).length := by
            simp only [RootedTree.vertices_node, List.flatMap_cons, List.filter_cons,
              List.filter_append]
            cases φ r <;> simp <;> omega
          rw [hlen_split, hfltR, hfltC, hC₁, hC₂, hsum]
    rw [hdecomp]
    set rRes := (forestCompCountsAux w lam (.node r cs) b).ret
    set cRes := (forestCompCountsAux w lam child (!b)).ret
    have hstep : forestCompCountsAux w lam (.node r (child :: cs)) b = (do
        let ((ra, rb), rdone) ← forestCompCountsAux w lam (.node r cs) b
        let ((ca, cb), cdone) ← forestCompCountsAux w lam child (!b)
        TimeM.tick 1
        if lam < w s(r, child.root) then
          return ((ra + ca, rb + cb), cdone ++ rdone)
        else
          return ((ra, rb), (ca, cb) :: (cdone ++ rdone))) := by rw [forestCompCountsAux]
    have hret_step : (forestCompCountsAux w lam (.node r (child :: cs)) b).ret =
        if lam < w s(r, child.root) then
          ((rRes.1.1 + cRes.1.1, rRes.1.2 + cRes.1.2), cRes.2 ++ rRes.2)
        else
          (rRes.1, cRes.1 :: (cRes.2 ++ rRes.2)) := by
      rw [hstep]
      simp only [TimeM.ret_bind, rRes, cRes]
      split_ifs <;> rfl
    change _ ↔
      (if b₀ = b then (forestCompCountsAux w lam (.node r (child :: cs)) b).ret.1.1
        else (forestCompCountsAux w lam (.node r (child :: cs)) b).ret.1.2) ≤ c ∧
      IsPairChoiceSum (forestCompCountsAux w lam (.node r (child :: cs)) b).ret.2
        (c - if b₀ = b then (forestCompCountsAux w lam (.node r (child :: cs)) b).ret.1.1
          else (forestCompCountsAux w lam (.node r (child :: cs)) b).ret.1.2)
    rw [hret_step]
    by_cases hgt : lam < w s(r, child.root)
    · -- Edge `(r, child.root)` is present in `T_{>λ}`, forcing `g = !b₀`.
      simp only [hgt, ↓reduceIte]
      have hiff_b : ((!b₀) = (!b)) ↔ (b₀ = b) := by cases b <;> cases b₀ <;> simp
      constructor
      · rintro ⟨g, c₁, c₂, hsum, hne, h1, h2⟩
        have hg : g = !b₀ := by
          have h := hne trivial
          cases b₀ <;> cases g <;> simp_all
        subst hg
        obtain ⟨hs₁, hp₁⟩ := (ihR b₀ c₁).mp h1
        obtain ⟨hs₂, hp₂⟩ := (ihC (!b₀) c₂).mp h2
        have hcond : (if (!b₀) = (!b) then cRes.1.1 else cRes.1.2) =
            (if b₀ = b then cRes.1.1 else cRes.1.2) := by
          simp [hiff_b]
        rw [hcond] at hs₂ hp₂
        by_cases hbb : b₀ = b
        · simp only [hbb, ↓reduceIte] at hs₁ hp₁ hs₂ hp₂ ⊢
          refine ⟨by omega, isPairChoiceSum_append.mpr ⟨c₂ - cRes.1.1, c₁ - rRes.1.1,
            by omega, hp₂, hp₁⟩⟩
        · simp only [hbb, ↓reduceIte] at hs₁ hp₁ hs₂ hp₂ ⊢
          refine ⟨by omega, isPairChoiceSum_append.mpr ⟨c₂ - cRes.1.2, c₁ - rRes.1.2,
            by omega, hp₂, hp₁⟩⟩
      · intro h
        by_cases hbb : b₀ = b
        · simp only [hbb, ↓reduceIte] at h
          have hle := h.1
          obtain ⟨d₂, d₁, hdsum, hd₂, hd₁⟩ := isPairChoiceSum_append.mp h.2
          refine ⟨!b₀, rRes.1.1 + d₁, cRes.1.1 + d₂, by omega,
            fun _ => by cases b₀ <;> simp, ?_, ?_⟩
          · exact (ihR b₀ _).mpr (by simp [hbb, hd₁])
          · exact (ihC (!b₀) _).mpr (by simp [hbb, hd₂])
        · simp only [hbb, ↓reduceIte] at h
          have hle := h.1
          obtain ⟨d₂, d₁, hdsum, hd₂, hd₁⟩ := isPairChoiceSum_append.mp h.2
          refine ⟨!b₀, rRes.1.2 + d₁, cRes.1.2 + d₂, by omega,
            fun _ => by cases b₀ <;> simp, ?_, ?_⟩
          · exact (ihR b₀ _).mpr (by simp [hbb, hd₁])
          · exact (ihC (!b₀) _).mpr (by
              have hne' : (!b₀) ≠ (!b) := fun h => hbb (hiff_b.mp h)
              simp [hne', hd₂])
    · -- Edge `(r, child.root)` is cut in `T_{>λ}`, so `g` is free (`!b` or `b`).
      simp only [hgt, ↓reduceIte]
      set rS := if b₀ = b then rRes.1.1 else rRes.1.2
      have hpair_eq : IsPairChoiceSum (cRes.1 :: (cRes.2 ++ rRes.2)) (c - rS) ↔
          (cRes.1.1 ≤ c - rS ∧ IsPairChoiceSum (cRes.2 ++ rRes.2) (c - rS - cRes.1.1)) ∨
          (cRes.1.2 ≤ c - rS ∧ IsPairChoiceSum (cRes.2 ++ rRes.2) (c - rS - cRes.1.2)) := by
        rcases cRes.1 with ⟨ca, cb⟩
        rfl
      change _ ↔ rS ≤ c ∧ IsPairChoiceSum (cRes.1 :: (cRes.2 ++ rRes.2)) (c - rS)
      rw [hpair_eq]
      constructor
      · rintro ⟨g, c₁, c₂, hsum, _, h1, h2⟩
        obtain ⟨hs₁, hp₁⟩ := (ihR b₀ c₁).mp h1
        obtain ⟨hs₂, hp₂⟩ := (ihC g c₂).mp h2
        have hs₁' : rS ≤ c₁ := hs₁
        have hp₁' : IsPairChoiceSum rRes.2 (c₁ - rS) := hp₁
        refine ⟨by omega, ?_⟩
        by_cases hgb : g = !b
        · simp only [hgb, ↓reduceIte] at hs₂ hp₂
          exact Or.inl ⟨by omega, isPairChoiceSum_append.mpr
            ⟨c₂ - cRes.1.1, c₁ - rS, by omega, hp₂, hp₁'⟩⟩
        · simp only [hgb, ↓reduceIte] at hs₂ hp₂
          exact Or.inr ⟨by omega, isPairChoiceSum_append.mpr
            ⟨c₂ - cRes.1.2, c₁ - rS, by omega, hp₂, hp₁'⟩⟩
      · rintro ⟨hle, (⟨hca, hrest⟩ | ⟨hcb, hrest⟩)⟩
        · obtain ⟨d₂, d₁, hdsum, hd₂, hd₁⟩ := isPairChoiceSum_append.mp hrest
          refine ⟨!b, rS + d₁, cRes.1.1 + d₂, by omega, False.elim, ?_, ?_⟩
          · exact (ihR b₀ _).mpr ⟨Nat.le_add_right _ _, by simpa [rS] using hd₁⟩
          · exact (ihC (!b) _).mpr (by simp [hd₂])
        · obtain ⟨d₂, d₁, hdsum, hd₂, hd₁⟩ := isPairChoiceSum_append.mp hrest
          refine ⟨b, rS + d₁, cRes.1.2 + d₂, by omega, False.elim, ?_, ?_⟩
          · exact (ihR b₀ _).mpr ⟨Nat.le_add_right _ _, by simpa [rS] using hd₁⟩
          · have hne : b ≠ !b := by cases b <;> decide
            exact (ihC b _).mpr ⟨by simp [hne], by simpa [hne] using hd₂⟩

private theorem not_mem_edges_self_sc {u : V} :
    ∀ {s : RootedTree V}, s.vertices.Nodup → (u, u) ∉ s.edges
  | .node r cs, hnd, he => by
    obtain ⟨hr_not, hcs_nd, _⟩ := RootedTree.nodup_node_spec hnd
    rw [RootedTree.mem_edges_node] at he
    rcases he with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
    · injection hpair with h1 h2
      rw [← h1, h2] at hr_not
      exact hr_not c' hc' c'.root_mem_vertices
    · exact not_mem_edges_self_sc (hcs_nd c' hc') hce

private theorem admitsProperTwoColoring_iff_isPairChoiceSum [Fintype V] {t : RootedTree V}
    {T : SimpleGraph V} (ht : t.Represents T) (w : Sym2 V → ℝ) (lam : ℝ) (c : ℕ) :
    AdmitsProperTwoColoring (thresholdGraph T w lam) c ↔
      IsPairChoiceSum (forestCompCounts w lam t).ret c := by
  rw [admitsProperTwoColoring_iff_hasZeroCard]
  simp only [forestCompCounts, TimeM.ret_bind, TimeM.ret_pure, IsPairChoiceSum]
  have hiff_sub : (∃ b₀ : Bool, HasSubtreeColoring t w lam b₀ c) ↔
      ∃ φ : V → Bool, IsProperTwoColoring (thresholdGraph T w lam) φ ∧ HasZeroCard φ c := by
    constructor
    · rintro ⟨b₀, φ, _, hedges, hcard⟩
      refine ⟨φ, ?_, ?_⟩
      · intro u v ⟨hadj, hgt⟩
        rw [← ht.2.2] at hadj
        rcases hadj.2 with huv | hvu
        · exact hedges u v huv hgt
        · exact (hedges v u hvu (by simpa [Sym2.eq_swap] using hgt)).symm
      · rw [hasZeroCard_iff, ← ht.count_false_eq_card_colorClass, hcard]
    · rintro ⟨φ, hφ, hcard⟩
      refine ⟨φ t.root, φ, rfl, ?_, ?_⟩
      · intro u v huv hgt
        have hne : u ≠ v := by
          rintro rfl
          exact not_mem_edges_self_sc ht.1 huv
        have hadj : T.Adj u v := by
          rw [← ht.2.2]
          exact ⟨hne, Or.inl huv⟩
        exact hφ ⟨hadj, hgt⟩
      · rw [ht.count_false_eq_card_colorClass]
        exact hcard
  rw [← hiff_sub]
  constructor
  · rintro ⟨b₀, hsub⟩
    have hc := (forestCompCountsAux_correct w lam t ht.1 false b₀ c).mp hsub
    cases b₀
    · exact Or.inl (by simpa using hc)
    · exact Or.inr (by simpa using hc)
  · rintro (h0 | h1)
    · exact ⟨false, (forestCompCountsAux_correct w lam t ht.1 false false c).mpr
        (by simpa using h0)⟩
    · exact ⟨true, (forestCompCountsAux_correct w lam t ht.1 false true c).mpr
        (by simpa using h1)⟩

/-- `O(n log² n)` threshold-forest feasibility decider for `T_{>λ}` via Avis's reduction and
FFT subset sum. -/
noncomputable def forestFeasibleSingleC (t : RootedTree V) (w : Sym2 V → ℝ) (lam : ℝ)
    (c : ℕ) : TimeM ℕ Bool := do
  let comps ← forestCompCounts w lam t
  TimeM.tick (2 * comps.length + 1)
  let base := (comps.map fun p => min p.1 p.2).sum
  let diffs := comps.map fun p => max p.1 p.2 - min p.1 p.2
  if c < base then
    return false
  else
    subsetSumDecideFFT diffs (c - base)

/-- Correctness of `forestFeasibleSingleC`: decides
`AdmitsProperTwoColoring (thresholdGraph T w lam) c`. -/
theorem forestFeasibleSingleC_ret [Fintype V] {t : RootedTree V} {T : SimpleGraph V}
    (ht : t.Represents T) (w : Sym2 V → ℝ) (lam : ℝ) (c : ℕ) :
    (forestFeasibleSingleC t w lam c).ret = true ↔
      AdmitsProperTwoColoring (thresholdGraph T w lam) c := by
  rw [admitsProperTwoColoring_iff_isPairChoiceSum ht, isPairChoiceSum_iff_subsetSum]
  simp only [forestFeasibleSingleC, TimeM.ret_bind]
  set comps := (forestCompCounts w lam t).ret
  set base := (comps.map fun p => min p.1 p.2).sum
  set diffs := comps.map fun p => max p.1 p.2 - min p.1 p.2
  by_cases hlt : c < base
  · simp only [hlt, ↓reduceIte, TimeM.ret_pure, Bool.false_eq_true, false_iff, not_and]
    omega
  · simp only [hlt, ↓reduceIte, subsetSumDecideFFT_ret]
    have hge : base ≤ c := by omega
    exact ⟨fun h => ⟨hge, h⟩, fun h => h.2⟩

private theorem sum_diff_le_pairTotal (l : List (ℕ × ℕ)) :
    (l.map fun p => max p.1 p.2 - min p.1 p.2).sum ≤ pairTotal l := by
  induction l with
  | nil => simp [pairTotal]
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.sum_cons, pairTotal] at ih ⊢
    have h1 : max a b - min a b ≤ a + b := by
      rcases le_total a b with h | h <;> simp [h] <;> omega
    omega

/-- `O(n log² n)` time bound for `forestFeasibleSingleC`. -/
theorem forestFeasibleSingleC_time_le (t : RootedTree V) (w : Sym2 V → ℝ) (lam : ℝ) (c : ℕ) :
    (forestFeasibleSingleC t w lam c).time ≤ 37 * t.size * (Nat.log 2 t.size + 1) ^ 2 + 4 := by
  have hstats := forestCompCountsAux_stats w lam t false
  set comps := (forestCompCounts w lam t).ret
  have hcomps_time : (forestCompCounts w lam t).time = 2 * t.size - 1 := by
    simp only [forestCompCounts, TimeM.time_bind, TimeM.time_pure, add_zero, hstats.1]
  have hcomps_len : comps.length ≤ t.size := by
    simp only [comps, forestCompCounts, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
    exact hstats.2.2
  have hcomps_tot : pairTotal comps = t.size := by
    simp only [comps, forestCompCounts, TimeM.ret_bind, TimeM.ret_pure, pairTotal, List.map_cons,
      List.sum_cons]
    exact hstats.2.1
  have hdiffs_len : (comps.map fun p => max p.1 p.2 - min p.1 p.2).length ≤ t.size := by
    simpa [List.length_map] using hcomps_len
  have hdiffs_sum : (comps.map fun p => max p.1 p.2 - min p.1 p.2).sum ≤ t.size :=
    (sum_diff_le_pairTotal comps).trans (le_of_eq hcomps_tot)
  have hbase_le : t.size ≤ t.size * (Nat.log 2 t.size + 1) ^ 2 :=
    Nat.le_mul_of_pos_right t.size (Nat.one_le_pow 2 _ (Nat.succ_pos _))
  have h37 : 37 * t.size * (Nat.log 2 t.size + 1) ^ 2 =
      33 * t.size * (Nat.log 2 t.size + 1) ^ 2 + 4 * (t.size * (Nat.log 2 t.size + 1) ^ 2) := by
    ring
  have htime_eq : (forestFeasibleSingleC t w lam c).time =
      (forestCompCounts w lam t).time +
        (2 * comps.length + 1 +
          (if c < (comps.map fun p => min p.1 p.2).sum then
            (pure false : TimeM ℕ Bool)
          else
            subsetSumDecideFFT (comps.map fun p => max p.1 p.2 - min p.1 p.2)
              (c - (comps.map fun p => min p.1 p.2).sum)).time) := by
    simp only [forestFeasibleSingleC, TimeM.time_bind, TimeM.time_tick, comps]
  rw [htime_eq, hcomps_time]
  split_ifs with hlt
  · simp only [TimeM.time_pure, add_zero]
    omega
  · have hfft := subsetSumDecideFFT_time_le hdiffs_len hdiffs_sum
      (c - (comps.map fun p => min p.1 p.2).sum)
    omega

end AvisReduction

/-! ### Part 3: Binary search over sorted tree-edge weights (Theorem 2.1 / `thm:single-c`) -/

section SingleCardinalityTheorem

variable {V : Type*}

/-- `O(n)` pass computing the sizes `(a₀, b₀)` of the two color classes of the unique (up to swap)
proper 2-coloring of a rooted tree `t`. -/
private def treeBipartitionCounts : RootedTree V → Bool → TimeM ℕ (ℕ × ℕ)
  | .node _ [], b => ⟨if b = false then (1, 0) else (0, 1), 1⟩
  | .node r (child :: cs), b => do
    let (ra, rb) ← treeBipartitionCounts (.node r cs) b
    let (ca, cb) ← treeBipartitionCounts child (!b)
    return (ra + ca, rb + cb)

private theorem treeBipartitionCounts_time :
    ∀ (t : RootedTree V) (b : Bool), (treeBipartitionCounts t b).time = t.size
  | .node _ [], b => by simp [treeBipartitionCounts]
  | .node r (child :: cs), b => by
    have ihR := treeBipartitionCounts_time (.node r cs) b
    have ihC := treeBipartitionCounts_time child (!b)
    simp only [treeBipartitionCounts, TimeM.time_bind, TimeM.time_pure, add_zero, ihR, ihC,
      RootedTree.size_node, List.map_cons, List.sum_cons]
    omega

private theorem treeBipartitionCounts_eq_forestComp (w : Sym2 V → ℝ) (lam : ℝ) :
    ∀ (t : RootedTree V) (b : Bool),
      (∀ u v, (u, v) ∈ t.edges → lam < w s(u, v)) →
      (forestCompCountsAux w lam t b).ret = ((treeBipartitionCounts t b).ret, [])
  | .node r [], b, _ => by
    simp [forestCompCountsAux, treeBipartitionCounts]
  | .node r (child :: cs), b, hall => by
    have hgt : lam < w s(r, child.root) :=
      hall r child.root (RootedTree.mem_edges_node.mpr (.inl ⟨child, List.mem_cons_self, rfl⟩))
    have hallR : ∀ u v, (u, v) ∈ (RootedTree.node r cs).edges → lam < w s(u, v) := by
      intro u v huv
      apply hall u v
      rw [RootedTree.mem_edges_node] at huv ⊢
      rcases huv with ⟨c', hc', hpair⟩ | ⟨c', hc', hce⟩
      · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hpair⟩
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hce⟩
    have hallC : ∀ u v, (u, v) ∈ child.edges → lam < w s(u, v) := fun u v huv =>
      hall u v (RootedTree.mem_edges_node.mpr (.inr ⟨child, List.mem_cons_self, huv⟩))
    have ihR := treeBipartitionCounts_eq_forestComp w lam (.node r cs) b hallR
    have ihC := treeBipartitionCounts_eq_forestComp w lam child (!b) hallC
    simp only [forestCompCountsAux, treeBipartitionCounts, TimeM.ret_bind, ihR, ihC, hgt,
      ↓reduceIte, TimeM.ret_pure, List.append_nil]

private theorem admitsProperTwoColoring_tree_iff_bipartitionCounts [Fintype V] {t : RootedTree V}
    {T : SimpleGraph V} (ht : t.Represents T) (c : ℕ) :
    AdmitsProperTwoColoring T c ↔
      (treeBipartitionCounts t false).ret.1 = c ∨ (treeBipartitionCounts t false).ret.2 = c := by
  let wConst : Sym2 V → ℝ := fun _ => 1
  have hT_eq : thresholdGraph T wConst 0 = T := by
    ext u v
    exact ⟨fun h => h.1, fun h => ⟨h, by simp [wConst]⟩⟩
  rw [← hT_eq, admitsProperTwoColoring_iff_isPairChoiceSum ht wConst 0 c]
  have heq := treeBipartitionCounts_eq_forestComp wConst 0 t false (fun _ _ _ => by simp [wConst])
  rcases hp : (treeBipartitionCounts t false).ret with ⟨a, b⟩
  rw [hp] at heq
  simp only [forestCompCounts, TimeM.ret_bind, TimeM.ret_pure, heq, IsPairChoiceSum]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (h | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- Monadic binary search matching `Cslib.Algorithms.Lean.lowerBound` and charging the cost of
each probe plus `1` tick per step. -/
private noncomputable def lowerBoundM (test : ℕ → TimeM ℕ Bool) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if _ : lo < hi then
    let mid := (lo + hi) / 2
    do
      let b ← test mid
      TimeM.tick 1
      if b then
        lowerBoundM test (mid + 1) hi
      else
        lowerBoundM test lo mid
  else
    pure lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem lowerBoundM_ret (test : ℕ → TimeM ℕ Bool) (lo hi : ℕ) :
    (lowerBoundM test lo hi).ret =
      Cslib.Algorithms.Lean.lowerBound (fun i => (test i).ret) lo hi := by
  have hstrong : ∀ d lo hi, hi - lo = d →
      (lowerBoundM test lo hi).ret =
        Cslib.Algorithms.Lean.lowerBound (fun i => (test i).ret) lo hi := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro lo hi hd
      rw [lowerBoundM, Cslib.Algorithms.Lean.lowerBound.eq_def]
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
        cases hb : (test ((lo + hi) / 2)).ret
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl
        · simp only [↓reduceIte]
          exact ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl
      · simp only [hlt, ↓reduceDIte, TimeM.ret_pure]
  exact hstrong (hi - lo) lo hi rfl

private theorem lowerBoundM_time_le (test : ℕ → TimeM ℕ Bool) (lo hi B : ℕ)
    (hB : ∀ m, lo ≤ m → m < hi → (test m).time ≤ B) :
    (lowerBoundM test lo hi).time ≤ (Nat.log 2 (hi - lo) + 1) * (B + 1) := by
  have hstrong : ∀ d lo hi, hi - lo = d →
      (∀ m, lo ≤ m → m < hi → (test m).time ≤ B) →
      (lowerBoundM test lo hi).time ≤ (Nat.log 2 (hi - lo) + 1) * (B + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro lo hi hd hB'
      rw [lowerBoundM]
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick]
        set mid := (lo + hi) / 2
        have hstep := hB' mid (by omega) (by omega)
        cases hb : (test mid).ret
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlen : hi - lo = 1
          · have hrec0 : (lowerBoundM test lo mid).time = 0 := by
              rw [lowerBoundM]
              simp only [show ¬(lo < mid) by omega, ↓reduceDIte, TimeM.time_pure]
            rw [hrec0, hlen]
            simp only [Nat.log_one_right, zero_add, one_mul]
            omega
          · have hsub := ih (mid - lo) (by omega) lo mid rfl
              (fun m hm1 hm2 => hB' m hm1 (by omega))
            have hhalf : mid - lo ≤ (hi - lo) / 2 := by omega
            have hlog_step : Nat.log 2 (mid - lo) + 1 ≤ Nat.log 2 (hi - lo) := by
              have h1 : Nat.log 2 (mid - lo) ≤ Nat.log 2 ((hi - lo) / 2) :=
                Nat.log_mono_right hhalf
              have h2 : Nat.log 2 (hi - lo) = Nat.log 2 ((hi - lo) / 2) + 1 :=
                Nat.log_of_one_lt_of_le one_lt_two (by omega)
              omega
            have hmul : (Nat.log 2 (mid - lo) + 1) * (B + 1) ≤
                Nat.log 2 (hi - lo) * (B + 1) := Nat.mul_le_mul_right _ hlog_step
            have hring : (Nat.log 2 (hi - lo) + 1) * (B + 1) =
                Nat.log 2 (hi - lo) * (B + 1) + (B + 1) := by ring
            omega
        · simp only [↓reduceIte]
          by_cases hlen : hi - lo = 1
          · have hrec0 : (lowerBoundM test (mid + 1) hi).time = 0 := by
              rw [lowerBoundM]
              simp only [show ¬(mid + 1 < hi) by omega, ↓reduceDIte, TimeM.time_pure]
            rw [hrec0, hlen]
            simp only [Nat.log_one_right, zero_add, one_mul]
            omega
          · have hsub := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl
              (fun m hm1 hm2 => hB' m (by omega) hm2)
            have hhalf : hi - (mid + 1) ≤ (hi - lo) / 2 := by omega
            have hlog_step : Nat.log 2 (hi - (mid + 1)) + 1 ≤ Nat.log 2 (hi - lo) := by
              have h1 : Nat.log 2 (hi - (mid + 1)) ≤ Nat.log 2 ((hi - lo) / 2) :=
                Nat.log_mono_right hhalf
              have h2 : Nat.log 2 (hi - lo) = Nat.log 2 ((hi - lo) / 2) + 1 :=
                Nat.log_of_one_lt_of_le one_lt_two (by omega)
              omega
            have hmul : (Nat.log 2 (hi - (mid + 1)) + 1) * (B + 1) ≤
                Nat.log 2 (hi - lo) * (B + 1) := Nat.mul_le_mul_right _ hlog_step
            have hring : (Nat.log 2 (hi - lo) + 1) * (B + 1) =
                Nat.log 2 (hi - lo) * (B + 1) + (B + 1) := by ring
            omega
      · simp only [hlt, ↓reduceDIte, TimeM.time_pure]
        exact Nat.zero_le _
  exact hstrong (hi - lo) lo hi rfl hB

/-- **Theorem 2.1 algorithm (`thm:single-c`)**: computes the single-cardinality bottleneck tree
2-coloring optimum `M*(c)` in `O(n log³ n) = O(n polylog n)` time by checking the `-∞` case,
sorting the `n - 1` tree-edge weights, and binary-searching with FFT subset-sum feasibility
tests. -/
noncomputable def bottleneckTreeSingleC (t : RootedTree V) (w : Sym2 V → ℝ) (c : ℕ) :
    TimeM ℕ (WithBot ℝ) := do
  let (a₀, b₀) ← treeBipartitionCounts t false
  TimeM.tick 1
  if a₀ = c ∨ b₀ = c then
    return ⊥
  else
    TimeM.tick t.size
    let ws := t.edges.map fun e => w s(e.1, e.2)
    let sorted ← TimeM.mergeSort ws
    let idx ← lowerBoundM (fun i => do
      let ok ← forestFeasibleSingleC t w (sorted.getD i 0) c
      return !ok) 0 sorted.length
    return ((sorted.getD idx 0 : ℝ) : WithBot ℝ)

/-- **Theorem 2.1 (`thm:single-c`, correctness)**: on any tree `T` represented by `t` and any
target cardinality `c ≤ |V|`, `bottleneckTreeSingleC t w c` returns the exact optimum `M*(c)`. -/
theorem bottleneckTreeSingleC_ret [Fintype V] {t : RootedTree V} {T : SimpleGraph V}
    (ht : t.Represents T) (w : Sym2 V → ℝ) {c : ℕ} (hc : c ≤ Fintype.card V) :
    ((bottleneckTreeSingleC t w c).ret : WithTop (WithBot ℝ)) = optTreeBottleneck T w c := by
  simp only [bottleneckTreeSingleC, TimeM.ret_bind]
  by_cases hbase : (treeBipartitionCounts t false).ret.1 = c ∨
      (treeBipartitionCounts t false).ret.2 = c
  · simp only [hbase, ↓reduceIte, TimeM.ret_pure]
    symm
    exact optTreeBottleneck_eq_bot_iff.mpr
      ((admitsProperTwoColoring_tree_iff_bipartitionCounts ht c).mpr hbase)
  · simp only [hbase, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, lowerBoundM_ret]
    have hnotT : ¬ AdmitsProperTwoColoring T c := fun h =>
      hbase ((admitsProperTwoColoring_tree_iff_bipartitionCounts ht c).mp h)
    obtain ⟨u, v, hadj, hopt, hfeas_uv, hmin_uv⟩ :=
      exists_treeEdge_eq_optTreeBottleneck (T := T) (w := w) hc hnotT
    set ws := t.edges.map fun e => w s(e.1, e.2)
    set sorted := (TimeM.mergeSort ws).ret
    have hsort_corr := TimeM.mergeSort_correct ws
    have hsorted : sorted.Pairwise (· ≤ ·) := hsort_corr.1
    have hperm : sorted.Perm ws := hsort_corr.2
    have huv_mem_ws : w s(u, v) ∈ ws := by
      rw [← ht.2.2] at hadj
      rcases hadj.2 with huv | hvu
      · exact List.mem_map.mpr ⟨(u, v), huv, rfl⟩
      · exact List.mem_map.mpr ⟨(v, u), hvu, by simp [Sym2.eq_swap]⟩
    have huv_mem_sorted : w s(u, v) ∈ sorted := hperm.mem_iff.mpr huv_mem_ws
    set test : ℕ → Bool := fun i => !(forestFeasibleSingleC t w (sorted.getD i 0) c).ret
    have htest_iff : ∀ i, test i = false ↔
        AdmitsProperTwoColoring (thresholdGraph T w (sorted.getD i 0)) c := by
      intro i
      simp only [test, Bool.not_eq_false', forestFeasibleSingleC_ret ht]
    have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < sorted.length →
        test m' = true → test m = true := by
      intro m m' _ hmm' hm' htrue
      by_contra hfalse
      have hmf : test m = false := Bool.eq_false_iff.mpr hfalse
      have hfeas_m := (htest_iff m).mp hmf
      have hle_w : sorted.getD m 0 ≤ sorted.getD m' 0 := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (lt_of_le_of_lt hmm' hm'), List.getElem?_eq_getElem hm',
          Option.getD_some]
        rcases eq_or_lt_of_le hmm' with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsorted m m' (lt_of_lt_of_le hlt (le_of_lt hm'))
            hm' hlt
      have hfeas_m' : AdmitsProperTwoColoring (thresholdGraph T w (sorted.getD m' 0)) c :=
        hfeas_m.mono (thresholdGraph_anti T w hle_w)
      have hcontra := (htest_iff m').mpr hfeas_m'
      rw [hcontra] at htrue
      exact Bool.false_ne_true htrue
    obtain ⟨h0, hle_len, hbefore, hafter⟩ :=
      Cslib.Algorithms.Lean.lowerBound_spec test hmono
    set idx := Cslib.Algorithms.Lean.lowerBound test 0 sorted.length
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp huv_mem_sorted
    have hj_false : test j = false := by
      rw [htest_iff]
      have hget : sorted.getD j 0 = w s(u, v) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, hj_eq]
      rwa [hget]
    have hidx_le_j : idx ≤ j := by
      by_contra hgt
      have hj_true : test j = true := hbefore j (Nat.zero_le j) (by omega)
      rw [hj_false] at hj_true
      exact Bool.false_ne_true hj_true
    have hidx_lt : idx < sorted.length := lt_of_le_of_lt hidx_le_j hj_lt
    have hidx_false : test idx = false := hafter idx le_rfl hidx_lt
    have hidx_feas := (htest_iff idx).mp hidx_false
    have hle1 : w s(u, v) ≤ sorted.getD idx 0 := hmin_uv _ hidx_feas
    have hle2 : sorted.getD idx 0 ≤ w s(u, v) := by
      rw [← hj_eq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      rcases eq_or_lt_of_le hidx_le_j with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsorted idx j hidx_lt hj_lt hlt
    rw [hopt, le_antisymm hle2 hle1]

/-- **Theorem 2.1 (`thm:single-c`, time complexity)**: `bottleneckTreeSingleC` runs in
`O(n log³ n) = O(n polylog n)` time. -/
theorem bottleneckTreeSingleC_time_le (t : RootedTree V) (w : Sym2 V → ℝ) (c : ℕ) :
    (bottleneckTreeSingleC t w c).time ≤
      43 * t.size * (Nat.log 2 t.size + 1) ^ 3 + 10 * t.size + 6 := by
  simp only [bottleneckTreeSingleC, TimeM.time_bind, TimeM.time_tick, treeBipartitionCounts_time]
  split_ifs with hbase
  · simp only [TimeM.time_pure, add_zero]
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    set ws := t.edges.map fun e => w s(e.1, e.2)
    set sorted := (TimeM.mergeSort ws).ret
    have hws_len : ws.length ≤ t.size := by
      have h1 := t.length_edges_add_one
      simp only [ws, List.length_map]
      omega
    have hsorted_len : sorted.length ≤ t.size := by
      simpa [sorted, TimeM.mergeSort_same_length] using hws_len
    have hsort_time : (TimeM.mergeSort ws).time ≤ t.size * (Nat.log 2 t.size + 1) := by
      have h1 := TimeM.mergeSort_time ws
      have h2 : Nat.clog 2 ws.length ≤ Nat.log 2 t.size + 1 :=
        (Nat.clog_mono_right 2 hws_len).trans (clog2_le_log2_add_one t.size)
      exact h1.trans (Nat.mul_le_mul hws_len h2)
    set B := 37 * t.size * (Nat.log 2 t.size + 1) ^ 2 + 4
    have hprobe : ∀ m, 0 ≤ m → m < sorted.length →
        ((do let ok ← forestFeasibleSingleC t w (sorted.getD m 0) c; return !ok) :
          TimeM ℕ Bool).time ≤ B := by
      intro m _ _
      simpa [TimeM.time_bind, TimeM.time_pure, B] using
        forestFeasibleSingleC_time_le t w (sorted.getD m 0) c
    have hbs := lowerBoundM_time_le _ 0 sorted.length B hprobe
    rw [Nat.sub_zero] at hbs
    have hlog_le : Nat.log 2 sorted.length ≤ Nat.log 2 t.size := Nat.log_mono_right hsorted_len
    have hbs_le : (Nat.log 2 sorted.length + 1) * (B + 1) ≤
        (Nat.log 2 t.size + 1) * (B + 1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hlog_le 1)
    set L := Nat.log 2 t.size + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have h1n : 1 ≤ t.size := t.one_le_size
    have hL_le_L3 : L ≤ L ^ 3 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * (L * L) := Nat.mul_le_mul_left L (Nat.mul_pos hL1 hL1)
        _ = L ^ 3 := by ring
    have htL_le : t.size * L ≤ t.size * L ^ 3 := Nat.mul_le_mul_left t.size hL_le_L3
    have h5L_le : 5 * L ≤ 5 * t.size * L ^ 3 := by
      calc 5 * L ≤ 5 * (t.size * L) := Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left L h1n)
        _ ≤ 5 * (t.size * L ^ 3) := Nat.mul_le_mul_left 5 htL_le
        _ = 5 * t.size * L ^ 3 := by ring
    have hexpand : L * (B + 1) = 37 * t.size * L ^ 3 + 5 * L := by
      dsimp [B]
      ring
    have h42 : 42 * t.size * L ^ 3 = 37 * t.size * L ^ 3 + 5 * t.size * L ^ 3 := by ring
    have hbs_final : (lowerBoundM (fun i => do
        let ok ← forestFeasibleSingleC t w (sorted.getD i 0) c
        return !ok) 0 sorted.length).time ≤ 42 * t.size * L ^ 3 := by
      have := hbs.trans hbs_le
      omega
    have hsort_final : (TimeM.mergeSort ws).time ≤ t.size * L ^ 3 := hsort_time.trans htL_le
    have h43 : 43 * t.size * L ^ 3 = 42 * t.size * L ^ 3 + t.size * L ^ 3 := by ring
    omega

/-- Dual `O(n log³ n)` single-cardinality bottleneck tree 2-coloring algorithm for 2-MDCC
(maximizing the lightest monochromatic tree edge). -/
noncomputable def bottleneckTreeMaxMinSingleC (t : RootedTree V) (w : Sym2 V → ℝ) (c : ℕ) :
    TimeM ℕ (WithTop ℝ) := do
  let res ← bottleneckTreeSingleC t (fun e => -w e) c
  TimeM.tick 1
  return negWithBot res

/-- Correctness of `bottleneckTreeMaxMinSingleC`: returns exact `optTreeMaxMin T w c`. -/
theorem bottleneckTreeMaxMinSingleC_ret [Fintype V] {t : RootedTree V} {T : SimpleGraph V}
    (ht : t.Represents T) (w : Sym2 V → ℝ) {c : ℕ} (hc : c ≤ Fintype.card V) :
    ((bottleneckTreeMaxMinSingleC t w c).ret : WithBot (WithTop ℝ)) = optTreeMaxMin T w c := by
  simp only [bottleneckTreeMaxMinSingleC, TimeM.ret_bind, TimeM.ret_pure]
  rw [optTreeMaxMin_eq_negWithTopWithBot_optTreeBottleneck_neg,
    ← bottleneckTreeSingleC_ret ht (fun e => -w e) hc]
  rfl

/-- `O(n log³ n)` time bound for `bottleneckTreeMaxMinSingleC`. -/
theorem bottleneckTreeMaxMinSingleC_time_le (t : RootedTree V) (w : Sym2 V → ℝ) (c : ℕ) :
    (bottleneckTreeMaxMinSingleC t w c).time ≤
      43 * t.size * (Nat.log 2 t.size + 1) ^ 3 + 10 * t.size + 7 := by
  simp only [bottleneckTreeMaxMinSingleC, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    add_zero]
  have h := bottleneckTreeSingleC_time_le t (fun e => -w e) c
  omega

end SingleCardinalityTheorem

end Papers.arxiv_2605_03431
