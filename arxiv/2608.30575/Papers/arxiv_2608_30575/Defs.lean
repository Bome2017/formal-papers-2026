module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ushangi Goginava, "A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue
Points", arXiv:2608.30575 (v1), https://arxiv.org/abs/2608.30575. Original paper copyright (c)
2026 Ushangi Goginava, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.MeasureTheory.Integral.Average

import PaperLib.Analysis.Fourier.Summability.Convergence

/-!
# Subsequential Cesàro Means, Convex Integer Sequences, and Belinsky's Conjecture

This module formalizes the foundational definitions and integral bridge identities from Section 1
of Ushangi Goginava, *A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue
Points* (`arXiv:2608.30575v1`): convex and strictly convex positive integer subsequences, the
Carleson–Trigub–Zagorodniĭ logarithmic growth condition, subsequential Dirichlet kernels and
subsequential Cesàro means on `AddCircle (2 * Real.pi)`, Lebesgue points on the circle together
with their periodic lift to open-ball Lebesgue points (`Papers.arxiv_2608_30575.IsLebesguePoint`)
on `ℝ`, and Belinsky's 1997 conjecture.

## Main declarations

* `Papers.arxiv_2608_30575.IsConvexNatSeq`, `Papers.arxiv_2608_30575.isConvexNatSeq_iff_int_diff`,
  `Papers.arxiv_2608_30575.IsStrictlyConvexNatSeq`,
  `Papers.arxiv_2608_30575.isStrictlyConvexNatSeq_iff_int_diff`,
  `Papers.arxiv_2608_30575.IsStrictlyConvexNatSeq.isConvexNatSeq`,
  `Papers.arxiv_2608_30575.IsPosIncreasingNatSeq`,
  `Papers.arxiv_2608_30575.IsPosIncreasingNatSeq.pos`,
  `Papers.arxiv_2608_30575.IsPosIncreasingNatSeq.strictMonoOn`: convex,
  strictly convex, and positive strictly increasing `ℕ → ℕ` sequences (indexed from `m ≥ 1`).
* `Papers.arxiv_2608_30575.HasCTZGrowth`, `Papers.arxiv_2608_30575.hasCTZGrowth_iff`,
  `Papers.arxiv_2608_30575.hasCTZGrowth_of_le_mul_pow`: the
  Carleson–Trigub–Zagorodniĭ growth bound `sup_{n ≥ 1} (log a_n / √n) < ∞` and its polynomial-growth
  sufficient condition.
* `Papers.arxiv_2608_30575.subseqDirichletKernel`, `Papers.arxiv_2608_30575.subseqCesaroMean`,
  `Papers.arxiv_2608_30575.circleDirichletKernel_two_pi_coe`,
  `Papers.arxiv_2608_30575.norm_circleDirichletKernel_le`,
  `Papers.arxiv_2608_30575.norm_subseqDirichletKernel_le`,
  `Papers.arxiv_2608_30575.subseqDirichletKernel_two_pi_coe_re`,
  `Papers.arxiv_2608_30575.circlePartialSum_eq_intervalIntegral`,
  `Papers.arxiv_2608_30575.subseqCesaroMean_eq_intervalIntegral`,
  `Papers.arxiv_2608_30575.subseqCesaroMean_zero_of_even_ofReal`: subsequential Dirichlet kernels
  `K_m`, subsequential Cesàro means `T_m^a f`, closed-form sine quotients, uniform bounds, and
  interval-integral representations on `[-π, π]` and `[0, π]`.
* `Papers.arxiv_2608_30575.IsCircleLebesguePoint`,
  `Papers.arxiv_2608_30575.isCircleLebesguePoint_iff_exists`,
  `Papers.arxiv_2608_30575.isCircleLebesguePoint_zero_iff`,
  `Papers.arxiv_2608_30575.isCircleLebesguePoint_ofReal_zero_of_even`,
  `Papers.arxiv_2608_30575.preciseRep`,
  `Papers.arxiv_2608_30575.IsLebesguePoint`,
  `Papers.arxiv_2608_30575.preciseRep_lift_of_isCircleLebesguePoint`,
  `Papers.arxiv_2608_30575.isLebesguePoint_lift_of_isCircleLebesguePoint`: periodic Lebesgue points
  on `AddCircle (2 * Real.pi)` and their exact bridge to Euclidean open-ball Lebesgue points on `ℝ`.
* `Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`,
  `Papers.arxiv_2608_30575.BelinskyConjecture`,
  `Papers.arxiv_2608_30575.BelinskyConjecture.to_sufficiency`: Belinsky's 1997 conjecture and its
  sufficiency direction.

## Source correspondence

* Section 1 (`belinsky_counterexample_31.08.tex`, lines 47–126):
  * Partial sums `S_n f`, Dirichlet kernel `D_n`, and circle Lebesgue points (lines 49–60):
    `Papers.arxiv_2608_30575.circleDirichletKernel_two_pi_coe`,
    `Papers.arxiv_2608_30575.circlePartialSum_eq_intervalIntegral`,
    `Papers.arxiv_2608_30575.IsCircleLebesguePoint`,
    `Papers.arxiv_2608_30575.isLebesguePoint_lift_of_isCircleLebesguePoint`.
  * Subsequential Cesàro means `\eqref{T}` (lines 62–68) and kernel `K_m` (lines 398–416, 448–454):
    `Papers.arxiv_2608_30575.subseqCesaroMean`, `Papers.arxiv_2608_30575.subseqDirichletKernel`,
    `Papers.arxiv_2608_30575.subseqCesaroMean_eq_intervalIntegral`,
    `Papers.arxiv_2608_30575.subseqCesaroMean_zero_of_even_ofReal`,
    `Papers.arxiv_2608_30575.norm_circleDirichletKernel_le`,
    `Papers.arxiv_2608_30575.norm_subseqDirichletKernel_le`,
    `Papers.arxiv_2608_30575.subseqDirichletKernel_two_pi_coe_re`.
  * Convexity and Carleson–Trigub–Zagorodniĭ condition `\eqref{CTZ}` (lines 80–88, 180–205):
    `Papers.arxiv_2608_30575.IsConvexNatSeq`, `Papers.arxiv_2608_30575.IsStrictlyConvexNatSeq`,
    `Papers.arxiv_2608_30575.IsPosIncreasingNatSeq`, `Papers.arxiv_2608_30575.HasCTZGrowth`,
    `Papers.arxiv_2608_30575.hasCTZGrowth_of_le_mul_pow`.
  * Conjecture 1 (Belinsky, 1997; lines 118–125): `Papers.arxiv_2608_30575.BelinskyConjecture`,
    `Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`,
    `Papers.arxiv_2608_30575.BelinskyConjecture.to_sufficiency`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Finset Topology

namespace Papers.arxiv_2608_30575

/-- Local positivity instance `0 < 2 * Real.pi` for `AddCircle (2 * Real.pi)`. -/
local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Convexity, Monotonicity, and Carleson–Trigub–Zagorodniĭ Growth of Integer Sequences -/

/-- A sequence `a : ℕ → ℕ` (indexed from `1`) is convex if `2 * a (m + 1) ≤ a m + a (m + 2)` for
every `m ≥ 1`, i.e., its first differences `a (m + 1) - a m` are nondecreasing for `m ≥ 1`. -/
def IsConvexNatSeq (a : ℕ → ℕ) : Prop :=
  ∀ m ≥ 1, 2 * a (m + 1) ≤ a m + a (m + 2)

/-- Definitional unfolding of `Papers.arxiv_2608_30575.IsConvexNatSeq`. -/
theorem isConvexNatSeq_def (a : ℕ → ℕ) :
    IsConvexNatSeq a = (∀ m ≥ 1, 2 * a (m + 1) ≤ a m + a (m + 2)) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2608_30575.IsConvexNatSeq`. -/
@[simp, grind =]
theorem isConvexNatSeq_iff {a : ℕ → ℕ} :
    IsConvexNatSeq a ↔ ∀ m ≥ 1, 2 * a (m + 1) ≤ a m + a (m + 2) := by
  rfl

/-- Integer-difference characterization of `Papers.arxiv_2608_30575.IsConvexNatSeq`: the first
differences `d_m = a_{m+1} - a_m` in `ℤ` satisfy `d_m ≤ d_{m+1}` for all `m ≥ 1`. -/
theorem isConvexNatSeq_iff_int_diff {a : ℕ → ℕ} :
    IsConvexNatSeq a ↔ ∀ m ≥ 1, (a (m + 1) : ℤ) - a m ≤ (a (m + 2) : ℤ) - a (m + 1) := by
  rw [isConvexNatSeq_iff]
  exact forall_congr' fun m ↦ imp_congr_right fun _ ↦ by omega

/-- A sequence `a : ℕ → ℕ` (indexed from `1`) is strictly convex if
`2 * a (m + 1) < a m + a (m + 2)` for every `m ≥ 1`, i.e., its first differences strictly increase
for `m ≥ 1`. -/
def IsStrictlyConvexNatSeq (a : ℕ → ℕ) : Prop :=
  ∀ m ≥ 1, 2 * a (m + 1) < a m + a (m + 2)

/-- Definitional unfolding of `Papers.arxiv_2608_30575.IsStrictlyConvexNatSeq`. -/
theorem isStrictlyConvexNatSeq_def (a : ℕ → ℕ) :
    IsStrictlyConvexNatSeq a = (∀ m ≥ 1, 2 * a (m + 1) < a m + a (m + 2)) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2608_30575.IsStrictlyConvexNatSeq`. -/
@[simp, grind =]
theorem isStrictlyConvexNatSeq_iff {a : ℕ → ℕ} :
    IsStrictlyConvexNatSeq a ↔ ∀ m ≥ 1, 2 * a (m + 1) < a m + a (m + 2) := by
  rfl

/-- Integer-difference characterization of `Papers.arxiv_2608_30575.IsStrictlyConvexNatSeq`: the
first differences `d_m = a_{m+1} - a_m` in `ℤ` satisfy `d_m < d_{m+1}` for all `m ≥ 1`. -/
theorem isStrictlyConvexNatSeq_iff_int_diff {a : ℕ → ℕ} :
    IsStrictlyConvexNatSeq a ↔
      ∀ m ≥ 1, (a (m + 1) : ℤ) - a m < (a (m + 2) : ℤ) - a (m + 1) := by
  rw [isStrictlyConvexNatSeq_iff]
  exact forall_congr' fun m ↦ imp_congr_right fun _ ↦ by omega

/-- Every strictly convex sequence on `m ≥ 1` is convex. -/
theorem IsStrictlyConvexNatSeq.isConvexNatSeq {a : ℕ → ℕ} (ha : IsStrictlyConvexNatSeq a) :
    IsConvexNatSeq a :=
  fun m hm ↦ (ha m hm).le

/-- A sequence `a : ℕ → ℕ` (indexed from `1`) is a positive strictly increasing sequence of
integers if `0 < a m` and `a m < a (m + 1)` for every `m ≥ 1`. -/
def IsPosIncreasingNatSeq (a : ℕ → ℕ) : Prop :=
  (∀ m ≥ 1, 0 < a m) ∧ (∀ m ≥ 1, a m < a (m + 1))

/-- Definitional unfolding of `Papers.arxiv_2608_30575.IsPosIncreasingNatSeq`. -/
theorem isPosIncreasingNatSeq_def (a : ℕ → ℕ) :
    IsPosIncreasingNatSeq a = ((∀ m ≥ 1, 0 < a m) ∧ (∀ m ≥ 1, a m < a (m + 1))) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2608_30575.IsPosIncreasingNatSeq`. -/
@[simp, grind =]
theorem isPosIncreasingNatSeq_iff {a : ℕ → ℕ} :
    IsPosIncreasingNatSeq a ↔ (∀ m ≥ 1, 0 < a m) ∧ (∀ m ≥ 1, a m < a (m + 1)) := by
  rfl

/-- Every term `a m` (`m ≥ 1`) of a positive increasing sequence is strictly positive. -/
theorem IsPosIncreasingNatSeq.pos {a : ℕ → ℕ} (ha : IsPosIncreasingNatSeq a) {m : ℕ}
    (hm : 1 ≤ m) : 0 < a m :=
  ha.1 m hm

/-- A positive increasing sequence `a : ℕ → ℕ` is strictly monotone on `Set.Ici 1`. -/
theorem IsPosIncreasingNatSeq.strictMonoOn {a : ℕ → ℕ} (ha : IsPosIncreasingNatSeq a) :
    StrictMonoOn a (Set.Ici 1) := by
  rintro m hm n - hmn
  induction n, hmn using Nat.le_induction with
  | base => exact ha.2 m hm
  | succ k hmk ih => exact ih.trans (ha.2 k (by omega))

/-- The Carleson–Trigub–Zagorodniĭ logarithmic growth condition
`sup_{n ≥ 1} (log a_n / √n) < ∞` for an integer sequence `a : ℕ → ℕ`. -/
def HasCTZGrowth (a : ℕ → ℕ) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ Real.log (a (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2608_30575.HasCTZGrowth`. -/
theorem hasCTZGrowth_def (a : ℕ → ℕ) :
    HasCTZGrowth a =
      BddAbove (Set.range fun n : ℕ ↦ Real.log (a (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  rfl

/-- Characterization of `Papers.arxiv_2608_30575.HasCTZGrowth` via a uniform real upper bound over
`n ≥ 1`. -/
@[simp, grind =]
theorem hasCTZGrowth_iff {a : ℕ → ℕ} :
    HasCTZGrowth a ↔ ∃ C : ℝ, ∀ n ≥ 1, Real.log (a n : ℝ) / Real.sqrt (n : ℝ) ≤ C := by
  rw [hasCTZGrowth_def, bddAbove_def]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n hn ↦ ?_⟩
    have hk : (n - 1) + 1 = n := by omega
    simpa only [hk] using hC (Real.log (a ((n - 1) + 1) : ℝ) / Real.sqrt (((n - 1) + 1 : ℕ) : ℝ))
      ⟨n - 1, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hC (k + 1) (by omega)

/-- Any sequence `a : ℕ → ℕ` of polynomial growth `(a n : ℝ) ≤ C₀ * (n : ℝ) ^ k` (`0 < C₀`, `n ≥ 1`)
satisfies the Carleson–Trigub–Zagorodniĭ growth condition `HasCTZGrowth a`. -/
theorem hasCTZGrowth_of_le_mul_pow {a : ℕ → ℕ} {C₀ : ℝ} {k : ℕ} (hC₀ : 0 < C₀)
    (ha : ∀ n ≥ 1, (a n : ℝ) ≤ C₀ * (n : ℝ) ^ k) : HasCTZGrowth a := by
  rw [hasCTZGrowth_iff]
  refine ⟨|Real.log C₀| + 2 * (k : ℝ), fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos (a n) with han0 | han_pos
  · rw [han0, Nat.cast_zero, Real.log_zero, zero_div]
    positivity
  · have han_real_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr han_pos
    have hlog_n : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      calc Real.log (n : ℝ)
          = Real.log (Real.sqrt (n : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; ring
        _ ≤ 2 * (Real.sqrt (n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hsqrt_pos) zero_le_two
        _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hlog_an : Real.log (a n : ℝ) ≤ (|Real.log C₀| + 2 * (k : ℝ)) * Real.sqrt (n : ℝ) := by
      calc Real.log (a n : ℝ)
          ≤ Real.log (C₀ * (n : ℝ) ^ k) := Real.log_le_log han_real_pos (ha n hn)
        _ = Real.log C₀ + (k : ℝ) * Real.log (n : ℝ) := by
            rw [Real.log_mul hC₀.ne' (pow_pos hn_pos k).ne', Real.log_pow]
        _ ≤ |Real.log C₀| * Real.sqrt (n : ℝ) + (k : ℝ) * (2 * Real.sqrt (n : ℝ)) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg k))
            calc Real.log C₀ ≤ |Real.log C₀| := le_abs_self _
              _ = |Real.log C₀| * 1 := (mul_one _).symm
              _ ≤ |Real.log C₀| * Real.sqrt (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqrt1 (abs_nonneg _)
        _ = (|Real.log C₀| + 2 * (k : ℝ)) * Real.sqrt (n : ℝ) := by ring
    exact (div_le_iff₀ hsqrt_pos).mpr hlog_an

/-! ### 2. Subsequential Dirichlet Kernels and Subsequential Cesàro Means on `AddCircle (2π)` -/

/-- The `m`-th subsequential Dirichlet kernel
`K_m(x) = m⁻¹ * ∑_{k = 1}^m D_{a_k}(x)` on `AddCircle (2 * Real.pi)` (`0` at `m = 0`). -/
def subseqDirichletKernel (a : ℕ → ℕ) (m : ℕ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Icc 1 m, AddCircle.circleDirichletKernel (a k) x

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.subseqDirichletKernel`. -/
theorem subseqDirichletKernel_def (a : ℕ → ℕ) (m : ℕ) :
    subseqDirichletKernel a m =
      fun x ↦ ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Icc 1 m, AddCircle.circleDirichletKernel (a k) x := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2608_30575.subseqDirichletKernel`. -/
@[simp, grind =]
theorem subseqDirichletKernel_apply (a : ℕ → ℕ) (m : ℕ) (x : AddCircle (2 * Real.pi)) :
    subseqDirichletKernel a m x =
      ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Icc 1 m, AddCircle.circleDirichletKernel (a k) x := by
  rfl

/-- At `m = 0`, `Papers.arxiv_2608_30575.subseqDirichletKernel` vanishes identically. -/
theorem subseqDirichletKernel_zero_left (a : ℕ → ℕ) (x : AddCircle (2 * Real.pi)) :
    subseqDirichletKernel a 0 x = 0 := by
  simp

/-- Evenness of `Papers.arxiv_2608_30575.subseqDirichletKernel` on `AddCircle (2 * Real.pi)`. -/
theorem subseqDirichletKernel_neg (a : ℕ → ℕ) (m : ℕ) (x : AddCircle (2 * Real.pi)) :
    subseqDirichletKernel a m (-x) = subseqDirichletKernel a m x := by
  simp

/-- Real-valuedness (`.im = 0`) of `Papers.arxiv_2608_30575.subseqDirichletKernel`. -/
theorem subseqDirichletKernel_im (a : ℕ → ℕ) (m : ℕ) (x : AddCircle (2 * Real.pi)) :
    (subseqDirichletKernel a m x).im = 0 := by
  rw [subseqDirichletKernel_apply]
  have hsum : ∑ k ∈ Finset.Icc 1 m, AddCircle.circleDirichletKernel (a k) x =
      ((∑ k ∈ Finset.Icc 1 m, (AddCircle.circleDirichletKernel (a k) x).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (AddCircle.ofReal_re_circleDirichletKernel (a k) x).symm
  rw [hsum, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Coercion of the real part of `Papers.arxiv_2608_30575.subseqDirichletKernel` recovers the
kernel value. -/
theorem ofReal_re_subseqDirichletKernel (a : ℕ → ℕ) (m : ℕ) (x : AddCircle (2 * Real.pi)) :
    ((subseqDirichletKernel a m x).re : ℂ) = subseqDirichletKernel a m x :=
  Complex.ext rfl (subseqDirichletKernel_im a m x).symm

/-- Continuity of `Papers.arxiv_2608_30575.subseqDirichletKernel a m` on
`AddCircle (2 * Real.pi)`. -/
@[fun_prop]
theorem continuous_subseqDirichletKernel (a : ℕ → ℕ) (m : ℕ) :
    Continuous (subseqDirichletKernel a m) := by
  rw [subseqDirichletKernel_def]
  fun_prop

/-- The `m`-th subsequential Cesàro mean
`(T_m^a f)(x) = m⁻¹ * ∑_{k = 1}^m (S_{a_k} f)(x)` on `AddCircle (2 * Real.pi)` (`0` at `m = 0`). -/
def subseqCesaroMean (a : ℕ → ℕ) (m : ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Icc 1 m, AddCircle.circlePartialSum (a k) f x

/-- Function-level definitional formula for `Papers.arxiv_2608_30575.subseqCesaroMean`. -/
theorem subseqCesaroMean_def (a : ℕ → ℕ) (m : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) :
    subseqCesaroMean a m f =
      fun x ↦ ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Icc 1 m, AddCircle.circlePartialSum (a k) f x := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2608_30575.subseqCesaroMean`. -/
@[simp, grind =]
theorem subseqCesaroMean_apply (a : ℕ → ℕ) (m : ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) :
    subseqCesaroMean a m f x =
      ((m : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.Icc 1 m, AddCircle.circlePartialSum (a k) f x := by
  rfl

/-- At `m = 0`, `Papers.arxiv_2608_30575.subseqCesaroMean` vanishes identically. -/
theorem subseqCesaroMean_zero_left (a : ℕ → ℕ) (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) :
    subseqCesaroMean a 0 f x = 0 := by
  simp

/-! ### 3. Closed-Form Kernel Identities, Uniform Bounds, and Interval-Integral Bridges -/

/-- Closed-form sine quotient `sin ((n + 1/2) t) / sin (t / 2)` for the `2π`-periodic Dirichlet
kernel at `(t : AddCircle (2 * Real.pi))` whenever `sin (t / 2) ≠ 0`. -/
theorem circleDirichletKernel_two_pi_coe (n : ℕ) {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi)) =
      ((Real.sin (((n : ℝ) + 1 / 2) * t) / Real.sin (t / 2) : ℝ) : ℂ) := by
  have harg₁ : Real.pi * t / (2 * Real.pi) = t / 2 := by
    field_simp [Real.pi_ne_zero]
  have harg₂ : (2 * (n : ℝ) + 1) * Real.pi * t / (2 * Real.pi) = ((n : ℝ) + 1 / 2) * t := by
    field_simp [Real.pi_ne_zero]
  rw [AddCircle.circleDirichletKernel_coe_of_sin_ne_zero n (harg₁.symm ▸ ht), harg₁, harg₂]

/-- Uniform pointwise bound `‖D_n(x)‖ ≤ 2 n + 1` for `AddCircle.circleDirichletKernel`. -/
theorem norm_circleDirichletKernel_le {T : ℝ} (n : ℕ) (x : AddCircle T) :
    ‖AddCircle.circleDirichletKernel n x‖ ≤ 2 * (n : ℝ) + 1 := by
  rw [AddCircle.circleDirichletKernel_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ)) n, ‖fourier k x‖ = (1 : ℝ) := fun k _ ↦ by
    rw [fourier_apply, Circle.norm_coe]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul,
    mul_one, show ((n : ℤ) + 1 + n).toNat = 2 * n + 1 by omega]
  push_cast
  exact le_rfl

/-- Uniform pointwise bound `‖K_m(x)‖ ≤ 2 B + 1` for
`Papers.arxiv_2608_30575.subseqDirichletKernel a m` when `1 ≤ m` and `a k ≤ B` for all
`k ∈ [1, m]`. -/
theorem norm_subseqDirichletKernel_le {a : ℕ → ℕ} {m B : ℕ} (hm : 1 ≤ m)
    (hB : ∀ k ∈ Finset.Icc 1 m, a k ≤ B) (x : AddCircle (2 * Real.pi)) :
    ‖subseqDirichletKernel a m x‖ ≤ 2 * (B : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [subseqDirichletKernel_apply, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc (m : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 m, AddCircle.circleDirichletKernel (a k) x‖
      ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖AddCircle.circleDirichletKernel (a k) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 1 m, (2 * (B : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
          (inv_nonneg.mpr hm_pos.le)
        have hak : (a k : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (hB k hk)
        linarith [norm_circleDirichletKernel_le (a k) x]
    _ = 2 * (B : ℝ) + 1 := by
        rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul,
          inv_mul_cancel_left₀ hm_pos.ne']

/-- Closed-form trigonometric representation
`((m⁻¹ * ∑_{k=1}^m sin ((a_k + 1/2) t)) / sin (t / 2))` for the real part of
`Papers.arxiv_2608_30575.subseqDirichletKernel a m` at `(t : AddCircle (2 * Real.pi))` for `1 ≤ m`
and `0 < t < π`. -/
theorem subseqDirichletKernel_two_pi_coe_re (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht₀ : 0 < t) (htπ : t < Real.pi) :
    (subseqDirichletKernel a m (t : AddCircle (2 * Real.pi))).re =
      ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, Real.sin (((a k : ℝ) + 1 / 2) * t)) /
        Real.sin (t / 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ne : Real.sin (t / 2) ≠ 0 := hsin_pos.ne'
  apply mul_left_cancel₀ (mul_ne_zero hm_ne hsin_ne)
  rw [subseqDirichletKernel_apply]
  have hsum : ∑ k ∈ Finset.Icc 1 m,
      AddCircle.circleDirichletKernel (a k) (t : AddCircle (2 * Real.pi)) =
        (((∑ k ∈ Finset.Icc 1 m, Real.sin (((a k : ℝ) + 1 / 2) * t)) / Real.sin (t / 2) : ℝ) :
          ℂ) := by
    simp_rw [circleDirichletKernel_two_pi_coe _ hsin_ne, ← Complex.ofReal_sum, Finset.sum_div]
  rw [hsum, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [hm_ne, hsin_ne]

private lemma circleConv_even_eq_intervalIntegral {k : AddCircle (2 * Real.pi) → ℂ}
    (hk_even : ∀ y, k (-y) = k y) {f : AddCircle (2 * Real.pi) → ℂ}
    (x : AddCircle (2 * Real.pi)) :
    AddCircle.circleConv k f x =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t in (-Real.pi)..Real.pi,
        k (t : AddCircle (2 * Real.pi)) * f (x + (t : AddCircle (2 * Real.pi))) := by
  rw [AddCircle.circleConv_apply, ← integral_neg_eq_self]
  have hcongr : (fun y : AddCircle (2 * Real.pi) ↦ k (-y) • f (x - -y)) =
      fun y ↦ k y * f (x + y) := by
    ext y
    rw [hk_even y, sub_neg_eq_add, smul_eq_mul]
  rw [hcongr, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
      (fun y : AddCircle (2 * Real.pi) ↦ k y * f (x + y)),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Interval-integral representation `(2π)⁻¹ * ∫_{-π}^π D_n(t) f(x + t) dt` of
`AddCircle.circlePartialSum n f x` for Haar-integrable `f : AddCircle (2 * Real.pi) → ℂ`. -/
theorem circlePartialSum_eq_intervalIntegral (n : ℕ) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (x : AddCircle (2 * Real.pi)) :
    AddCircle.circlePartialSum n f x =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t in (-Real.pi)..Real.pi,
        AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi)) *
          f (x + (t : AddCircle (2 * Real.pi))) := by
  rw [AddCircle.circlePartialSum_eq_circleConv n hf x]
  exact circleConv_even_eq_intervalIntegral (AddCircle.circleDirichletKernel_neg n) x

/-- Interval-integral representation `(2π)⁻¹ * ∫_{-π}^π K_m(t) f(x + t) dt` of
`Papers.arxiv_2608_30575.subseqCesaroMean a m f x` for Haar-integrable
`f : AddCircle (2 * Real.pi) → ℂ`. -/
theorem subseqCesaroMean_eq_intervalIntegral (a : ℕ → ℕ) (m : ℕ)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (2 * Real.pi)) :
    subseqCesaroMean a m f x =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t in (-Real.pi)..Real.pi,
        subseqDirichletKernel a m (t : AddCircle (2 * Real.pi)) *
          f (x + (t : AddCircle (2 * Real.pi))) := by
  have hconv : subseqCesaroMean a m f x =
      AddCircle.circleConv (subseqDirichletKernel a m) f x := by
    rw [subseqCesaroMean_apply, AddCircle.circleConv_apply]
    simp_rw [fun k ↦ AddCircle.circlePartialSum_eq_circleConv (a k) hf x,
      AddCircle.circleConv_apply]
    rw [← integral_finsetSum _ fun k _ ↦
      AddCircle.integrable_circleConv_slice_of_continuous_left
        (AddCircle.continuous_circleDirichletKernel (a k)) hf x,
      ← smul_eq_mul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [subseqDirichletKernel_apply]
    simp only [smul_eq_mul]
    rw [← Finset.sum_mul, mul_assoc]
  rw [hconv]
  exact circleConv_even_eq_intervalIntegral (subseqDirichletKernel_neg a m) x

private lemma intervalIntegrable_lift_of_integrable {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi) :
    IntervalIntegrable (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi))) volume a b := by
  have hg_vol : Integrable g (volume : Measure (AddCircle (2 * Real.pi))) :=
    hg.smul_measure ENNReal.ofReal_ne_top
  have hg_Ioc : IntegrableOn (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi)))
      (Set.Ioc (-Real.pi) Real.pi) volume := by
    have hmp :=
      (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)).integrable_comp_of_integrable
        hg_vol
    change IntegrableOn (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi)))
      (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) volume at hmp
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hmp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hg_Ioc.mono_set (Set.Ioc_subset_Ioc ha hb)

private lemma intervalIntegral_symm_of_even {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (heven : ∀ y, g (-y) = g y) {c : ℝ}
    (hc₀ : 0 ≤ c) (hcπ : c ≤ Real.pi) :
    ∫ t in (-c)..c, g (t : AddCircle (2 * Real.pi)) =
      2 * ∫ t in (0 : ℝ)..c, g (t : AddCircle (2 * Real.pi)) := by
  have hint_left : IntervalIntegrable (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi)))
      volume (-c) 0 :=
    intervalIntegrable_lift_of_integrable hg (by linarith) (by linarith) (by linarith)
  have hint_right : IntervalIntegrable (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi)))
      volume 0 c :=
    intervalIntegrable_lift_of_integrable hg (by linarith [Real.pi_pos]) hc₀ hcπ
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hleft : ∫ t in (-c)..(0 : ℝ), g (t : AddCircle (2 * Real.pi)) =
      ∫ t in (0 : ℝ)..c, g (t : AddCircle (2 * Real.pi)) := by
    have hfun : (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi))) =
        fun t : ℝ ↦ g ((-t : ℝ) : AddCircle (2 * Real.pi)) := by
      ext t
      rw [QuotientAddGroup.mk_neg, heven]
    conv_lhs => rw [hfun]
    simpa using intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi))) (a := -c) (b := 0)
  linarith

/-- Half-period real cosine-kernel integral formula
`π⁻¹ * ∫_0^π f(t) * (K_m(t)).re dt` for `Papers.arxiv_2608_30575.subseqCesaroMean` at `0` when
`f : AddCircle (2 * Real.pi) → ℝ` is Haar-integrable and even (`f (-y) = f y`). -/
theorem subseqCesaroMean_zero_of_even_ofReal (a : ℕ → ℕ) (m : ℕ)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Integrable f AddCircle.haarAddCircle)
    (heven : ∀ y, f (-y) = f y) :
    subseqCesaroMean a m (fun y ↦ (f y : ℂ)) 0 =
      ((Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
        f (t : AddCircle (2 * Real.pi)) *
          (subseqDirichletKernel a m (t : AddCircle (2 * Real.pi))).re : ℝ) : ℂ) := by
  have hf_c : Integrable (fun y ↦ (f y : ℂ)) AddCircle.haarAddCircle := hf.ofReal
  rw [subseqCesaroMean_eq_intervalIntegral a m hf_c 0]
  set G : AddCircle (2 * Real.pi) → ℝ :=
    fun y ↦ f y * (subseqDirichletKernel a m y).re
  have hcongr : (fun t : ℝ ↦ subseqDirichletKernel a m (t : AddCircle (2 * Real.pi)) *
      (f (0 + (t : AddCircle (2 * Real.pi))) : ℂ)) =
        fun t : ℝ ↦ ((G (t : AddCircle (2 * Real.pi)) : ℝ) : ℂ) := by
    ext t
    rw [zero_add, ← ofReal_re_subseqDirichletKernel a m (t : AddCircle (2 * Real.pi)),
      ← Complex.ofReal_mul, mul_comm]
  rw [hcongr, intervalIntegral.integral_ofReal]
  have hG_int : Integrable G AddCircle.haarAddCircle := by
    have hK_cont : Continuous (fun y ↦ (subseqDirichletKernel a m y).re) :=
      Complex.continuous_re.comp (continuous_subseqDirichletKernel a m)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
    refine (hf.norm.mul_const M).mono'
      (hf.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM y (mem_univ y))
      (abs_nonneg _)
  have hG_even : ∀ y, G (-y) = G y := fun y ↦ by
    simp only [G, heven y, subseqDirichletKernel_neg]
  rw [intervalIntegral_symm_of_even hG_int hG_even Real.pi_pos.le le_rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [G]
  push_cast
  field_simp [hpi]

/-! ### 4. Lebesgue Points on `AddCircle (2π)` and Bridge to Open-Ball Lebesgue Points on `ℝ` -/

/-- A point `x : AddCircle (2 * Real.pi)` is a **circle Lebesgue point** of
`f : AddCircle (2 * Real.pi) → ℂ` if for every real representative `x₀` of `x`,
`(2 h)⁻¹ * ∫_{x₀ - h}^{x₀ + h} ‖f(t) - f(x)‖ dt → 0` as `h → 0⁺`. -/
def IsCircleLebesguePoint (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : Prop :=
  ∀ x₀ : ℝ, (x₀ : AddCircle (2 * Real.pi)) = x →
    Tendsto (fun h : ℝ ↦
      (2 * h)⁻¹ * ∫ t in (x₀ - h)..(x₀ + h), ‖f (t : AddCircle (2 * Real.pi)) - f x‖)
      (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2608_30575.IsCircleLebesguePoint`. -/
theorem isCircleLebesguePoint_def (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) :
    IsCircleLebesguePoint f x =
      (∀ x₀ : ℝ, (x₀ : AddCircle (2 * Real.pi)) = x →
        Tendsto (fun h : ℝ ↦
          (2 * h)⁻¹ * ∫ t in (x₀ - h)..(x₀ + h), ‖f (t : AddCircle (2 * Real.pi)) - f x‖)
          (𝓝[>] 0) (𝓝 0)) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2608_30575.IsCircleLebesguePoint`. -/
@[simp, grind =]
theorem isCircleLebesguePoint_iff {f : AddCircle (2 * Real.pi) → ℂ}
    {x : AddCircle (2 * Real.pi)} :
    IsCircleLebesguePoint f x ↔
      ∀ x₀ : ℝ, (x₀ : AddCircle (2 * Real.pi)) = x →
        Tendsto (fun h : ℝ ↦
          (2 * h)⁻¹ * ∫ t in (x₀ - h)..(x₀ + h), ‖f (t : AddCircle (2 * Real.pi)) - f x‖)
          (𝓝[>] 0) (𝓝 0) := by
  rfl

/-- Periodic representative invariance of `Papers.arxiv_2608_30575.IsCircleLebesguePoint`: checking
the symmetric interval-average limit at a single real representative `x₀` of `x` is equivalent to
checking it at every real representative of `x`. -/
theorem isCircleLebesguePoint_iff_exists {f : AddCircle (2 * Real.pi) → ℂ}
    {x : AddCircle (2 * Real.pi)} :
    IsCircleLebesguePoint f x ↔
      ∃ x₀ : ℝ, (x₀ : AddCircle (2 * Real.pi)) = x ∧
        Tendsto (fun h : ℝ ↦
          (2 * h)⁻¹ * ∫ t in (x₀ - h)..(x₀ + h), ‖f (t : AddCircle (2 * Real.pi)) - f x‖)
          (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hx
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact ⟨x₀, rfl, hx x₀ rfl⟩
  · rintro ⟨x₁, hx₁, hlim⟩ x₀ hx₀
    have hd_coe : ((x₀ - x₁ : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hx₀, hx₁, sub_self]
    refine hlim.congr fun h ↦ ?_
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ ‖f (t : AddCircle (2 * Real.pi)) - f x‖) (x₀ - x₁) (a := x₁ - h) (b := x₁ + h)
    rw [show x₁ - h + (x₀ - x₁) = x₀ - h by ring,
      show x₁ + h + (x₀ - x₁) = x₀ + h by ring] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [QuotientAddGroup.mk_add, hd_coe, add_zero]

/-- Specialization of `Papers.arxiv_2608_30575.IsCircleLebesguePoint` at
`0 : AddCircle (2 * Real.pi)` using the canonical representative `0 : ℝ`. -/
theorem isCircleLebesguePoint_zero_iff {f : AddCircle (2 * Real.pi) → ℂ} :
    IsCircleLebesguePoint f 0 ↔
      Tendsto (fun h : ℝ ↦
        (2 * h)⁻¹ * ∫ t in (-h)..h, ‖f (t : AddCircle (2 * Real.pi)) - f 0‖)
        (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hx
    simpa using hx 0 (by simp)
  · intro hlim
    exact isCircleLebesguePoint_iff_exists.mpr ⟨0, by simp, by simpa using hlim⟩

/-- For a Haar-integrable even real function `f : AddCircle (2 * Real.pi) → ℝ`, the origin
`0 : AddCircle (2 * Real.pi)` is a circle Lebesgue point of `y ↦ (f y : ℂ)` whenever the one-sided
averages `h⁻¹ * ∫_0^h |f(t) - f(0)| dt` tend to `0` as `h → 0⁺`. -/
theorem isCircleLebesguePoint_ofReal_zero_of_even {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (heven : ∀ y, f (-y) = f y)
    (hlim : Tendsto (fun h : ℝ ↦
      h⁻¹ * ∫ t in (0 : ℝ)..h, |f (t : AddCircle (2 * Real.pi)) - f 0|) (𝓝[>] 0) (𝓝 0)) :
    IsCircleLebesguePoint (fun y ↦ (f y : ℂ)) 0 := by
  rw [isCircleLebesguePoint_zero_iff]
  set g : AddCircle (2 * Real.pi) → ℝ := fun y ↦ |f y - f 0|
  have hg_int : Integrable g AddCircle.haarAddCircle :=
    (hf.sub (integrable_const (f 0))).abs
  have hg_even : ∀ y, g (-y) = g y := fun y ↦ by simp only [g, heven y]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with h hh
  have hnorm : (fun t : ℝ ↦ ‖(f (t : AddCircle (2 * Real.pi)) : ℂ) - (f 0 : ℂ)‖) =
      fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi)) := by
    ext t
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, intervalIntegral_symm_of_even hg_int hg_even hh.1.le hh.2.le]
  have hh_ne : h ≠ 0 := hh.1.ne'
  dsimp only [g]
  field_simp [hh_ne]

/-- The open-ball precise representative of `f : α → ℝ` with respect to `μ` at `x`: the limit of
the open-ball averages `⨍ y in Metric.ball x r, f y ∂μ` as `r → 0⁺`, or `0` if no such limit
exists. -/
def preciseRep {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (x : α) : ℝ :=
  @dite ℝ (∃ c : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 c))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- A point `x` is an open-ball Lebesgue point of `f : α → ℝ` with respect to `μ` if `f` is locally
integrable at `x`, the open-ball averages converge to `preciseRep μ f x`, and the open-ball mean
oscillation `⨍ y in Metric.ball x r, |f y - preciseRep μ f x| ∂μ` tends to `0` as `r → 0⁺`. -/
def IsLebesguePoint {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (x : α) : Prop :=
  IntegrableAtFilter f (𝓝 x) μ ∧
    Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (preciseRep μ f x)) ∧
    Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |f y - preciseRep μ f x| ∂μ) (𝓝[>] 0) (𝓝 0)

private lemma isLebesguePoint_of_tendsto_average_abs_sub {F : ℝ → ℝ} {x₀ c : ℝ}
    (hint : IntegrableAtFilter F (𝓝 x₀) volume)
    (havg : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x₀ r, |F y - c| ∂volume) (𝓝[>] 0) (𝓝 0)) :
    preciseRep volume F x₀ = c ∧ IsLebesguePoint volume F x₀ := by
  have ⟨s, hs_mem, hs_int⟩ := hint
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hs_mem
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) δ,
      |(⨍ y in Metric.ball x₀ r, F y ∂volume) - c| ≤
        ⨍ y in Metric.ball x₀ r, |F y - c| ∂volume := by
    intro r hr
    have hF_int : IntegrableOn F (Metric.ball x₀ r) volume :=
      hs_int.mono_set ((Metric.ball_subset_ball hr.2.le).trans hδ_sub)
    have hvol : volume (Metric.ball x₀ r) = ENNReal.ofReal (2 * r) := by
      rw [Real.ball_eq_Ioo, Real.volume_Ioo, show x₀ + r - (x₀ - r) = 2 * r by ring]
    have hreal : volume.real (Metric.ball x₀ r) = 2 * r := by
      rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by linarith [hr.1])]
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Metric.ball x₀ r) volume :=
      integrableOn_const (hs := by rw [hvol]; exact ENNReal.ofReal_ne_top)
    have h2r : (2 * r) ≠ 0 := by linarith [hr.1]
    have hdiff : (⨍ y in Metric.ball x₀ r, F y ∂volume) - c =
        (2 * r)⁻¹ * ∫ y in Metric.ball x₀ r, (F y - c) ∂volume := by
      rw [setAverage_eq, smul_eq_mul, hreal, integral_sub hF_int hc_int, setIntegral_const,
        smul_eq_mul, hreal, mul_sub, inv_mul_cancel_left₀ h2r]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (by linarith [hr.1] : 0 < 2 * r)),
      setAverage_eq, smul_eq_mul, hreal]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith [hr.1]))
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Metric.ball x₀ r)) (fun y : ℝ ↦ F y - c)
  have hlim : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x₀ r, F y ∂volume) (𝓝[>] 0) (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ, (Metric.tendsto_nhds.mp havg) ε hε] with r hr hrε
    rw [Real.dist_eq] at hrε ⊢
    rw [sub_zero] at hrε
    exact (hbound r hr).trans_lt ((le_abs_self _).trans_lt hrε)
  have hprep : preciseRep volume F x₀ = c := by
    have hex : ∃ c' : ℝ,
        Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x₀ r, F y ∂volume) (𝓝[>] 0) (𝓝 c') :=
      ⟨c, hlim⟩
    rw [preciseRep, dite_eq_left hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) hlim
  exact ⟨hprep, hint, by rw [hprep]; exact hlim, by rw [hprep]; exact havg⟩

private lemma preciseRep_and_isLebesguePoint_lift_of_isCircleLebesguePoint
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Integrable f AddCircle.haarAddCircle)
    {x : AddCircle (2 * Real.pi)} (hx : IsCircleLebesguePoint (fun y ↦ (f y : ℂ)) x)
    {x₀ : ℝ} (hx₀ : (x₀ : AddCircle (2 * Real.pi)) = x) :
    preciseRep volume (fun t : ℝ ↦ f (t : AddCircle (2 * Real.pi))) x₀ = f x ∧
      IsLebesguePoint volume
        (fun t : ℝ ↦ f (t : AddCircle (2 * Real.pi))) x₀ := by
  set F : ℝ → ℝ := fun t ↦ f (t : AddCircle (2 * Real.pi))
  have hint : IntegrableAtFilter F (𝓝 x₀) volume := by
    have hf_vol : Integrable f (volume : Measure (AddCircle (2 * Real.pi))) :=
      hf.smul_measure ENNReal.ofReal_ne_top
    have hmp : IntegrableOn F (Set.Ioc (x₀ - Real.pi) (x₀ - Real.pi + 2 * Real.pi)) volume :=
      (AddCircle.measurePreserving_mk (2 * Real.pi)
        (x₀ - Real.pi)).integrable_comp_of_integrable hf_vol
    have hmp' : IntegrableOn F (Set.Ioc (x₀ - Real.pi) (x₀ + Real.pi)) volume := by
      rwa [show x₀ - Real.pi + 2 * Real.pi = x₀ + Real.pi by ring] at hmp
    exact ⟨Set.Ioo (x₀ - Real.pi) (x₀ + Real.pi),
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      hmp'.mono_set Set.Ioo_subset_Ioc_self⟩
  have havg : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x₀ r, |F y - f x| ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine (hx x₀ hx₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.ball_eq_Ioo, setAverage_eq, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      show x₀ + r - (x₀ - r) = 2 * r by ring, ENNReal.toReal_ofReal (by linarith),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [F]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact isLebesguePoint_of_tendsto_average_abs_sub hint havg

/-- At any circle Lebesgue point `x` of a Haar-integrable `f : AddCircle (2 * Real.pi) → ℝ`, the
open-ball precise representative `Papers.arxiv_2608_30575.preciseRep volume` of its `2π`-periodic
lift on `ℝ` at any real lift `x₀` of `x` equals `f x`. -/
theorem preciseRep_lift_of_isCircleLebesguePoint {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) {x : AddCircle (2 * Real.pi)}
    (hx : IsCircleLebesguePoint (fun y ↦ (f y : ℂ)) x) {x₀ : ℝ}
    (hx₀ : (x₀ : AddCircle (2 * Real.pi)) = x) :
    preciseRep volume (fun t : ℝ ↦ f (t : AddCircle (2 * Real.pi))) x₀ = f x :=
  (preciseRep_and_isLebesguePoint_lift_of_isCircleLebesguePoint hf hx hx₀).1

/-- Bridge from `Papers.arxiv_2608_30575.IsCircleLebesguePoint` on `AddCircle (2 * Real.pi)` to
`Papers.arxiv_2608_30575.IsLebesguePoint` on `ℝ`: if `f : AddCircle (2 * Real.pi) → ℝ` is
Haar-integrable and `x` is a circle Lebesgue point of `y ↦ (f y : ℂ)`, then every real
representative `x₀` of `x` is a Euclidean open-ball Lebesgue point of the periodic lift
`t ↦ f (t : AddCircle (2 * Real.pi))`. -/
theorem isLebesguePoint_lift_of_isCircleLebesguePoint {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) {x : AddCircle (2 * Real.pi)}
    (hx : IsCircleLebesguePoint (fun y ↦ (f y : ℂ)) x) {x₀ : ℝ}
    (hx₀ : (x₀ : AddCircle (2 * Real.pi)) = x) :
    IsLebesguePoint volume (fun t : ℝ ↦ f (t : AddCircle (2 * Real.pi))) x₀ :=
  (preciseRep_and_isLebesguePoint_lift_of_isCircleLebesguePoint hf hx hx₀).2

/-! ### 5. Belinsky's Conjecture on Subsequential Cesàro Means at Lebesgue Points -/

/-- The sufficiency assertion of Belinsky's 1997 conjecture: for every convex positive strictly
increasing sequence `a : ℕ → ℕ` satisfying `HasCTZGrowth a`, the subsequential Cesàro means
`subseqCesaroMean a m f x` converge to `f x` as `m → ∞` at every circle Lebesgue point `x` of every
Haar-integrable function `f : AddCircle (2 * Real.pi) → ℂ`. -/
def BelinskySufficiencyConjecture : Prop :=
  ∀ a : ℕ → ℕ, IsConvexNatSeq a → IsPosIncreasingNatSeq a → HasCTZGrowth a →
    ∀ f : AddCircle (2 * Real.pi) → ℂ, Integrable f AddCircle.haarAddCircle →
      ∀ x : AddCircle (2 * Real.pi), IsCircleLebesguePoint f x →
        Tendsto (fun m : ℕ ↦ subseqCesaroMean a m f x) atTop (𝓝 (f x))

/-- Definitional unfolding of `Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`. -/
theorem belinskySufficiencyConjecture_def :
    BelinskySufficiencyConjecture =
      (∀ a : ℕ → ℕ, IsConvexNatSeq a → IsPosIncreasingNatSeq a → HasCTZGrowth a →
        ∀ f : AddCircle (2 * Real.pi) → ℂ, Integrable f AddCircle.haarAddCircle →
          ∀ x : AddCircle (2 * Real.pi), IsCircleLebesguePoint f x →
            Tendsto (fun m : ℕ ↦ subseqCesaroMean a m f x) atTop (𝓝 (f x))) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`. -/
@[simp, grind =]
theorem belinskySufficiencyConjecture_iff :
    BelinskySufficiencyConjecture ↔
      ∀ a : ℕ → ℕ, IsConvexNatSeq a → IsPosIncreasingNatSeq a → HasCTZGrowth a →
        ∀ f : AddCircle (2 * Real.pi) → ℂ, Integrable f AddCircle.haarAddCircle →
          ∀ x : AddCircle (2 * Real.pi), IsCircleLebesguePoint f x →
            Tendsto (fun m : ℕ ↦ subseqCesaroMean a m f x) atTop (𝓝 (f x)) := by
  rfl

/-- Belinsky's 1997 conjecture: for every convex positive strictly increasing sequence `a : ℕ → ℕ`,
the Carleson–Trigub–Zagorodniĭ growth condition `HasCTZGrowth a` is necessary and sufficient for
`subseqCesaroMean a m f x` to converge to `f x` as `m → ∞` at every circle Lebesgue point `x` of
every Haar-integrable function `f : AddCircle (2 * Real.pi) → ℂ`. -/
def BelinskyConjecture : Prop :=
  ∀ a : ℕ → ℕ, IsConvexNatSeq a → IsPosIncreasingNatSeq a →
    (HasCTZGrowth a ↔
      ∀ f : AddCircle (2 * Real.pi) → ℂ, Integrable f AddCircle.haarAddCircle →
        ∀ x : AddCircle (2 * Real.pi), IsCircleLebesguePoint f x →
          Tendsto (fun m : ℕ ↦ subseqCesaroMean a m f x) atTop (𝓝 (f x)))

/-- Definitional unfolding of `Papers.arxiv_2608_30575.BelinskyConjecture`. -/
theorem belinskyConjecture_def :
    BelinskyConjecture =
      (∀ a : ℕ → ℕ, IsConvexNatSeq a → IsPosIncreasingNatSeq a →
        (HasCTZGrowth a ↔
          ∀ f : AddCircle (2 * Real.pi) → ℂ, Integrable f AddCircle.haarAddCircle →
            ∀ x : AddCircle (2 * Real.pi), IsCircleLebesguePoint f x →
              Tendsto (fun m : ℕ ↦ subseqCesaroMean a m f x) atTop (𝓝 (f x)))) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2608_30575.BelinskyConjecture`. -/
@[simp, grind =]
theorem belinskyConjecture_iff :
    BelinskyConjecture ↔
      ∀ a : ℕ → ℕ, IsConvexNatSeq a → IsPosIncreasingNatSeq a →
        (HasCTZGrowth a ↔
          ∀ f : AddCircle (2 * Real.pi) → ℂ, Integrable f AddCircle.haarAddCircle →
            ∀ x : AddCircle (2 * Real.pi), IsCircleLebesguePoint f x →
              Tendsto (fun m : ℕ ↦ subseqCesaroMean a m f x) atTop (𝓝 (f x))) := by
  rfl

/-- Projection from `Papers.arxiv_2608_30575.BelinskyConjecture` to its sufficiency direction
`Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`. -/
theorem BelinskyConjecture.to_sufficiency (h : BelinskyConjecture) :
    BelinskySufficiencyConjecture :=
  fun a hconv hpos hctz ↦ (h a hconv hpos).mp hctz

end Papers.arxiv_2608_30575

end
