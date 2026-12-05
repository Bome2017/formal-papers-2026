module

/- Source paper attribution (adapted work):
   Adapted from: Aimin Guo, "Exceptional sets for compositions involving Euler's
   function, the sum-of-divisors function and Dedekind's function", arXiv:2608.19972,
   https://arxiv.org/abs/2608.19972. Copyright (c) 2026 Aimin Guo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.NumberTheory.LSeries.Classical

/-!
# Core Definitions and Basic Arithmetic APIs for Exceptional Sets

This module defines the iterated real logarithm, the exceptional sets and prime-nondivisibility
counts for compositions of Euler's totient function `Nat.totient`, the sum-of-divisors function
`ArithmeticFunction.sigma 1`, and Dedekind's function `ArithmeticFunction.dedekindPsi`, together
with elementary pointwise comparisons, prime-product inequalities, and concrete sanity benchmarks
including Soundararajan's counterexample `n = 39270` to Sándor's conjecture
`Nat.totient (ArithmeticFunction.dedekindPsi n) ≤ n`.

## Main declarations

- `Papers.arxiv_2608_19972.iterLog`: `k`-fold iterated real logarithm `Real.log^[k] x`, with
  `iterLog_def`, `iterLog_zero`, `iterLog_one`, `iterLog_succ`, `iterLog_two`, `iterLog_three`,
  positivity, monotonicity, and `tendsto_iterLog_atTop`.
- `Papers.arxiv_2608_19972.fixedPhiPsiSet`, `Papers.arxiv_2608_19972.fixedPhiSigmaSet`:
  fixed-threshold exceptional sets `{1 ≤ n ≤ x : c * n ≤ φ(ψ(n))}` and
  `{1 ≤ n ≤ x : c * n ≤ φ(σ(n))}`.
- `Papers.arxiv_2608_19972.varPhiPsiSet`, `Papers.arxiv_2608_19972.varPhiSigmaSet`:
  variable-threshold exceptional sets `G_g(x)` and `H_h(x)`.
- `Papers.arxiv_2608_19972.smallPsiPsiSet`, `Papers.arxiv_2608_19972.smallPsiSigmaSet`,
  `Papers.arxiv_2608_19972.smallIterPsiSet`: lower-tail exceptional sets for `ψ(ψ(n))`, `ψ(σ(n))`,
  and iterates `ψ^[k](n)`.
- `Papers.arxiv_2608_19972.nonDivPsiCount`, `Papers.arxiv_2608_19972.nonDivSigmaCount`: counts
  `T_p(x)` and `S_p(x)` of positive integers `n ≤ x` with `p ∤ ψ(n)` and `p ∤ σ(n)`.
- `Papers.arxiv_2608_19972.self_le_dedekindPsi`, `Papers.arxiv_2608_19972.self_le_sigma_one`,
  `Papers.arxiv_2608_19972.dedekindPsi_le_sigma_one`,
  `Papers.arxiv_2608_19972.dedekindPsi_iterate_two_le`,
  `Papers.arxiv_2608_19972.smallIterPsiSet_subset_smallPsiPsiSet`,
  `Papers.arxiv_2608_19972.totient_le_mul_prod_prime_lt`,
  `Papers.arxiv_2608_19972.mul_prod_prime_le_dedekindPsi`:
  pointwise arithmetic comparisons and Euler-product bounds.
- `Papers.arxiv_2608_19972.soundararajan_counterexample`,
  `Papers.arxiv_2608_19972.mem_fixedPhiPsiSet_one_39270`:
  verification of `39270 < φ(ψ(39270))`.

## Source correspondence

- `main.tex` (arXiv:2608.19972):
  - Section 1 (`\label{thm:fixed-c}`, `\label{thm-2}`, `\label{thm-4}`, `\label{cor:iterations}`):
    `iterLog`, `fixedPhiPsiSet`, `fixedPhiSigmaSet`, `varPhiPsiSet`, `varPhiSigmaSet`,
    `smallPsiPsiSet`, `smallPsiSigmaSet`, `smallIterPsiSet`, `totient_le_mul_prod_prime_lt`.
  - Section 2 (`T_p(x)`, line 405): `nonDivPsiCount`.
  - Section 5 (`S_p(x)`, line 1648, and proof of `\label{cor:iterations}`):
    `nonDivSigmaCount`, `self_le_dedekindPsi`, `self_le_sigma_one`,
    `dedekindPsi_iterate_two_le`, `smallIterPsiSet_subset_smallPsiPsiSet`,
    `mul_prod_prime_le_dedekindPsi`.
  - Acknowledgments (line 1705): `soundararajan_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_19972

open Filter Finset

/-! ### Iterated logarithms -/

section IteratedLog

/-- The `k`-fold iterated real natural logarithm `Real.log^[k] x`. -/
def iterLog (k : ℕ) (x : ℝ) : ℝ := Real.log^[k] x

/-- Definitional formula `iterLog k x = Real.log^[k] x`. -/
theorem iterLog_def (k : ℕ) (x : ℝ) : iterLog k x = Real.log^[k] x := rfl

@[simp, grind =]
theorem iterLog_zero (x : ℝ) : iterLog 0 x = x := rfl

@[simp, grind =]
theorem iterLog_one (x : ℝ) : iterLog 1 x = Real.log x := rfl

@[simp, grind =]
theorem iterLog_succ (k : ℕ) (x : ℝ) : iterLog (k + 1) x = Real.log (iterLog k x) :=
  Function.iterate_succ_apply' Real.log k x

/-- Order-two iterated logarithm `iterLog 2 x = Real.log (Real.log x)`. -/
theorem iterLog_two (x : ℝ) : iterLog 2 x = Real.log (Real.log x) := rfl

/-- Order-three iterated logarithm `iterLog 3 x = Real.log (Real.log (Real.log x))`. -/
theorem iterLog_three (x : ℝ) : iterLog 3 x = Real.log (Real.log (Real.log x)) := rfl

/-- Additive composition law `iterLog (i + j) x = iterLog i (iterLog j x)`. -/
theorem iterLog_add (i j : ℕ) (x : ℝ) : iterLog (i + j) x = iterLog i (iterLog j x) := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih]

/-- For every `k : ℕ`, `iterLog k` diverges to `+∞` as `x → +∞`. -/
theorem tendsto_iterLog_atTop (k : ℕ) : Tendsto (iterLog k) atTop atTop := by
  induction k with
  | zero =>
    have h0 : iterLog 0 = id := funext iterLog_zero
    rw [h0]
    exact tendsto_id
  | succ k ih =>
    have hs : iterLog (k + 1) = fun x ↦ Real.log (iterLog k x) := funext (iterLog_succ k)
    rw [hs]
    exact Real.tendsto_log_atTop.comp ih

/-- If `1 ≤ x`, then `0 ≤ iterLog 1 x`. -/
theorem iterLog_one_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ iterLog 1 x :=
  Real.log_nonneg hx

/-- If `1 < x`, then `0 < iterLog 1 x`. -/
theorem iterLog_one_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < iterLog 1 x :=
  Real.log_pos hx

/-- If `Real.exp 1 < x`, then `1 < iterLog 1 x`. -/
theorem one_lt_iterLog_one_of_exp_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < iterLog 1 x := by
  rw [iterLog_one, Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx)]
  exact hx

/-- If `Real.exp 1 < x`, then `0 < iterLog 2 x`. -/
theorem iterLog_two_pos_of_exp_lt {x : ℝ} (hx : Real.exp 1 < x) : 0 < iterLog 2 x :=
  Real.log_pos (one_lt_iterLog_one_of_exp_lt hx)

/-- If `Real.exp (Real.exp 1) ≤ x`, then `1 ≤ iterLog 2 x`. -/
theorem one_le_iterLog_two_of_exp_exp_le {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    1 ≤ iterLog 2 x := by
  have hx1 : Real.exp 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx)).mpr hx
  rw [iterLog_two, Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx1)]
  exact hx1

/-- If `Real.exp (Real.exp 1) < x`, then `1 < iterLog 2 x`. -/
theorem one_lt_iterLog_two_of_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    1 < iterLog 2 x := by
  have hx1 : Real.exp 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx)).mpr hx
  rw [iterLog_two, Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx1)]
  exact hx1

/-- If `Real.exp (Real.exp 1) ≤ x`, then `0 ≤ iterLog 3 x`. -/
theorem iterLog_three_nonneg_of_exp_exp_le {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    0 ≤ iterLog 3 x :=
  Real.log_nonneg (one_le_iterLog_two_of_exp_exp_le hx)

/-- If `Real.exp (Real.exp 1) < x`, then `0 < iterLog 3 x`. -/
theorem iterLog_three_pos_of_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    0 < iterLog 3 x :=
  Real.log_pos (one_lt_iterLog_two_of_exp_exp_lt hx)

/-- If `Real.exp (Real.exp (Real.exp 1)) < x`, then `1 < iterLog 3 x`. -/
theorem one_lt_iterLog_three_of_exp_exp_exp_lt {x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp 1)) < x) : 1 < iterLog 3 x := by
  have hx1 : Real.exp (Real.exp 1) < Real.log x :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx)).mpr hx
  have hx2 : Real.exp 1 < Real.log (Real.log x) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx1)).mpr hx1
  rw [iterLog_three, Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx2)]
  exact hx2

/-- If `Real.exp (Real.exp (Real.exp 1)) < x`, then `0 < iterLog 4 x`. -/
theorem iterLog_four_pos_of_exp_exp_exp_lt {x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp 1)) < x) : 0 < iterLog 4 x := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, iterLog_succ]
  exact Real.log_pos (one_lt_iterLog_three_of_exp_exp_exp_lt hx)

/-- Monotonicity of `iterLog 1` on `(0, ∞)`. -/
theorem iterLog_one_le_iterLog_one {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    iterLog 1 x ≤ iterLog 1 y :=
  Real.log_le_log hx hxy

/-- Strict monotonicity of `iterLog 1` on `(0, ∞)`. -/
theorem iterLog_one_lt_iterLog_one {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    iterLog 1 x < iterLog 1 y :=
  Real.log_lt_log hx hxy

/-- Monotonicity of `iterLog 2` on `(1, ∞)`. -/
theorem iterLog_two_le_iterLog_two {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    iterLog 2 x ≤ iterLog 2 y :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hxy)

/-- Strict monotonicity of `iterLog 2` on `(1, ∞)`. -/
theorem iterLog_two_lt_iterLog_two {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    iterLog 2 x < iterLog 2 y :=
  Real.log_lt_log (Real.log_pos hx) (Real.log_lt_log (zero_lt_one.trans hx) hxy)

/-- Monotonicity of `iterLog 3` on `(Real.exp 1, ∞)`. -/
theorem iterLog_three_le_iterLog_three {x y : ℝ} (hx : Real.exp 1 < x) (hxy : x ≤ y) :
    iterLog 3 x ≤ iterLog 3 y := by
  have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]) hx
  exact Real.log_le_log (iterLog_two_pos_of_exp_lt hx) (iterLog_two_le_iterLog_two hx1 hxy)

/-- Strict monotonicity of `iterLog 3` on `(Real.exp 1, ∞)`. -/
theorem iterLog_three_lt_iterLog_three {x y : ℝ} (hx : Real.exp 1 < x) (hxy : x < y) :
    iterLog 3 x < iterLog 3 y := by
  have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]) hx
  exact Real.log_lt_log (iterLog_two_pos_of_exp_lt hx) (iterLog_two_lt_iterLog_two hx1 hxy)

/-- Strict monotonicity of `iterLog 1` as `StrictMonoOn` on `(0, ∞)`. -/
theorem strictMonoOn_iterLog_one : StrictMonoOn (iterLog 1) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ iterLog_one_lt_iterLog_one hx hxy

/-- Strict monotonicity of `iterLog 2` as `StrictMonoOn` on `(1, ∞)`. -/
theorem strictMonoOn_iterLog_two : StrictMonoOn (iterLog 2) (Set.Ioi 1) :=
  fun _ hx _ _ hxy ↦ iterLog_two_lt_iterLog_two hx hxy

/-- Strict monotonicity of `iterLog 3` as `StrictMonoOn` on `(Real.exp 1, ∞)`. -/
theorem strictMonoOn_iterLog_three : StrictMonoOn (iterLog 3) (Set.Ioi (Real.exp 1)) :=
  fun _ hx _ _ hxy ↦ iterLog_three_lt_iterLog_three hx hxy

/-- Whenever `0 < iterLog k x`, `iterLog (k + 1) x < iterLog k x`. -/
theorem iterLog_succ_lt {k : ℕ} {x : ℝ} (hx : 0 < iterLog k x) :
    iterLog (k + 1) x < iterLog k x := by
  rw [iterLog_succ]
  linarith [Real.log_le_sub_one_of_pos hx]

end IteratedLog

/-! ### Exceptional sets and non-divisibility counts -/

section ExceptionalSetsDefs

/-- Exceptional set `{1 ≤ n ≤ x : c * n ≤ φ(ψ(n))}` for fixed threshold `c`. -/
def fixedPhiPsiSet (c x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.dedekindPsi n) : ℝ))

/-- Definitional characterization of `fixedPhiPsiSet`. -/
theorem fixedPhiPsiSet_def (c x : ℝ) :
    fixedPhiPsiSet c x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.dedekindPsi n) : ℝ)) := rfl

@[simp, grind =]
theorem mem_fixedPhiPsiSet {c x : ℝ} {n : ℕ} :
    n ∈ fixedPhiPsiSet c x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        c * (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.dedekindPsi n) : ℝ) := by
  simp [fixedPhiPsiSet_def, and_assoc]

/-- Exceptional set `{1 ≤ n ≤ x : c * n ≤ φ(σ(n))}` for fixed threshold `c`. -/
def fixedPhiSigmaSet (c x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ))

/-- Definitional characterization of `fixedPhiSigmaSet`. -/
theorem fixedPhiSigmaSet_def (c x : ℝ) :
    fixedPhiSigmaSet c x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)) := rfl

@[simp, grind =]
theorem mem_fixedPhiSigmaSet {c x : ℝ} {n : ℕ} :
    n ∈ fixedPhiSigmaSet c x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        c * (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ) := by
  simp [fixedPhiSigmaSet_def, and_assoc]

/-- Variable-threshold exceptional set `G_g(x) = {1 ≤ n ≤ x : n / g(n) ≤ φ(ψ(n))}`. -/
def varPhiPsiSet (g : ℝ → ℝ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ (n : ℝ) / g (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.dedekindPsi n) : ℝ))

/-- Definitional characterization of `varPhiPsiSet`. -/
theorem varPhiPsiSet_def (g : ℝ → ℝ) (x : ℝ) :
    varPhiPsiSet g x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ (n : ℝ) / g (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.dedekindPsi n) : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_varPhiPsiSet {g : ℝ → ℝ} {x : ℝ} {n : ℕ} :
    n ∈ varPhiPsiSet g x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        (n : ℝ) / g (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.dedekindPsi n) : ℝ) := by
  simp [varPhiPsiSet_def, and_assoc]

/-- Variable-threshold exceptional set `H_h(x) = {1 ≤ n ≤ x : n / h(n) ≤ φ(σ(n))}`. -/
def varPhiSigmaSet (h : ℝ → ℝ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ (n : ℝ) / h (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ))

/-- Definitional characterization of `varPhiSigmaSet`. -/
theorem varPhiSigmaSet_def (h : ℝ → ℝ) (x : ℝ) :
    varPhiSigmaSet h x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ (n : ℝ) / h (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_varPhiSigmaSet {h : ℝ → ℝ} {x : ℝ} {n : ℕ} :
    n ∈ varPhiSigmaSet h x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        (n : ℝ) / h (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ) := by
  simp [varPhiSigmaSet_def, and_assoc]

/-- Exceptional set `{1 ≤ n ≤ x : ψ(ψ(n)) ≤ c * n}`. -/
def smallPsiPsiSet (c x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n ↦ (ArithmeticFunction.dedekindPsi (ArithmeticFunction.dedekindPsi n) : ℝ) ≤ c * (n : ℝ))

/-- Definitional characterization of `smallPsiPsiSet`. -/
theorem smallPsiPsiSet_def (c x : ℝ) :
    smallPsiPsiSet c x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦
          (ArithmeticFunction.dedekindPsi (ArithmeticFunction.dedekindPsi n) : ℝ) ≤ c * (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_smallPsiPsiSet {c x : ℝ} {n : ℕ} :
    n ∈ smallPsiPsiSet c x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        (ArithmeticFunction.dedekindPsi (ArithmeticFunction.dedekindPsi n) : ℝ) ≤ c * (n : ℝ) := by
  simp [smallPsiPsiSet_def, and_assoc]

/-- Exceptional set `{1 ≤ n ≤ x : ψ(σ(n)) ≤ c * n}`. -/
def smallPsiSigmaSet (c x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n ↦ (ArithmeticFunction.dedekindPsi (ArithmeticFunction.sigma 1 n) : ℝ) ≤ c * (n : ℝ))

/-- Definitional characterization of `smallPsiSigmaSet`. -/
theorem smallPsiSigmaSet_def (c x : ℝ) :
    smallPsiSigmaSet c x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦
          (ArithmeticFunction.dedekindPsi (ArithmeticFunction.sigma 1 n) : ℝ) ≤ c * (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_smallPsiSigmaSet {c x : ℝ} {n : ℕ} :
    n ∈ smallPsiSigmaSet c x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        (ArithmeticFunction.dedekindPsi (ArithmeticFunction.sigma 1 n) : ℝ) ≤ c * (n : ℝ) := by
  simp [smallPsiSigmaSet_def, and_assoc]

/-- Exceptional set `{1 ≤ n ≤ x : ψ^[k](n) ≤ c * n}` for the `k`-fold iterate of `ψ`. -/
def smallIterPsiSet (k : ℕ) (c x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n ↦ ((ArithmeticFunction.dedekindPsi^[k]) n : ℝ) ≤ c * (n : ℝ))

/-- Definitional characterization of `smallIterPsiSet`. -/
theorem smallIterPsiSet_def (k : ℕ) (c x : ℝ) :
    smallIterPsiSet k c x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ((ArithmeticFunction.dedekindPsi^[k]) n : ℝ) ≤ c * (n : ℝ)) := rfl

@[simp, grind =]
theorem mem_smallIterPsiSet {k : ℕ} {c x : ℝ} {n : ℕ} :
    n ∈ smallIterPsiSet k c x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ ((ArithmeticFunction.dedekindPsi^[k]) n : ℝ) ≤ c * (n : ℝ) := by
  simp [smallIterPsiSet_def, and_assoc]

/-- Count `T_p(x) = #{1 ≤ n ≤ x : ¬ p ∣ ψ(n)}` of positive integers up to `x` whose `ψ`-value is
not divisible by `p`. -/
def nonDivPsiCount (p : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.dedekindPsi n)).card

/-- Definitional formula for `nonDivPsiCount`. -/
theorem nonDivPsiCount_def (p : ℕ) (x : ℝ) :
    nonDivPsiCount p x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.dedekindPsi n)).card := rfl

/-- Trivial upper bound `nonDivPsiCount p x ≤ ⌊x⌋₊`. -/
theorem nonDivPsiCount_le (p : ℕ) (x : ℝ) : nonDivPsiCount p x ≤ ⌊x⌋₊ := by
  rw [nonDivPsiCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Real upper bound `(nonDivPsiCount p x : ℝ) ≤ x` when `0 ≤ x`. -/
theorem cast_nonDivPsiCount_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (nonDivPsiCount p x : ℝ) ≤ x :=
  (Nat.cast_le.mpr (nonDivPsiCount_le p x)).trans (Nat.floor_le hx)

/-- Monotonicity of `nonDivPsiCount p` in `x`. -/
theorem nonDivPsiCount_mono (p : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    nonDivPsiCount p x ≤ nonDivPsiCount p y := by
  rw [nonDivPsiCount_def, nonDivPsiCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- Count `S_p(x) = #{1 ≤ n ≤ x : ¬ p ∣ σ(n)}` of positive integers up to `x` whose `σ`-value is
not divisible by `p`. -/
def nonDivSigmaCount (p : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.sigma 1 n)).card

/-- Definitional formula for `nonDivSigmaCount`. -/
theorem nonDivSigmaCount_def (p : ℕ) (x : ℝ) :
    nonDivSigmaCount p x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.sigma 1 n)).card := rfl

/-- Trivial upper bound `nonDivSigmaCount p x ≤ ⌊x⌋₊`. -/
theorem nonDivSigmaCount_le (p : ℕ) (x : ℝ) : nonDivSigmaCount p x ≤ ⌊x⌋₊ := by
  rw [nonDivSigmaCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Real upper bound `(nonDivSigmaCount p x : ℝ) ≤ x` when `0 ≤ x`. -/
theorem cast_nonDivSigmaCount_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (nonDivSigmaCount p x : ℝ) ≤ x :=
  (Nat.cast_le.mpr (nonDivSigmaCount_le p x)).trans (Nat.floor_le hx)

/-- Monotonicity of `nonDivSigmaCount p` in `x`. -/
theorem nonDivSigmaCount_mono (p : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    nonDivSigmaCount p x ≤ nonDivSigmaCount p y := by
  rw [nonDivSigmaCount_def, nonDivSigmaCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- Exact identification `smallIterPsiSet 2 c x = smallPsiPsiSet c x`. -/
theorem smallIterPsiSet_two (c x : ℝ) : smallIterPsiSet 2 c x = smallPsiPsiSet c x := by
  ext n
  simp [Function.iterate_succ_apply']

/-- Monotonicity of `fixedPhiPsiSet` in `x`. -/
theorem fixedPhiPsiSet_mono_right (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    fixedPhiPsiSet c x ⊆ fixedPhiPsiSet c y := by
  intro n hn
  simp only [mem_fixedPhiPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans (Nat.floor_mono hxy), hn.2.2⟩

/-- Antitonicity of `fixedPhiPsiSet` in the threshold `c`. -/
theorem fixedPhiPsiSet_anti_left {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : ℝ) :
    fixedPhiPsiSet c₂ x ⊆ fixedPhiPsiSet c₁ x := by
  intro n hn
  simp only [mem_fixedPhiPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)).trans hn.2.2⟩

/-- Cardinality bound `(fixedPhiPsiSet c x).card ≤ ⌊x⌋₊`. -/
theorem card_fixedPhiPsiSet_le (c x : ℝ) : (fixedPhiPsiSet c x).card ≤ ⌊x⌋₊ := by
  rw [fixedPhiPsiSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Monotonicity of `fixedPhiSigmaSet` in `x`. -/
theorem fixedPhiSigmaSet_mono_right (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    fixedPhiSigmaSet c x ⊆ fixedPhiSigmaSet c y := by
  intro n hn
  simp only [mem_fixedPhiSigmaSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans (Nat.floor_mono hxy), hn.2.2⟩

/-- Antitonicity of `fixedPhiSigmaSet` in the threshold `c`. -/
theorem fixedPhiSigmaSet_anti_left {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : ℝ) :
    fixedPhiSigmaSet c₂ x ⊆ fixedPhiSigmaSet c₁ x := by
  intro n hn
  simp only [mem_fixedPhiSigmaSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)).trans hn.2.2⟩

/-- Cardinality bound `(fixedPhiSigmaSet c x).card ≤ ⌊x⌋₊`. -/
theorem card_fixedPhiSigmaSet_le (c x : ℝ) : (fixedPhiSigmaSet c x).card ≤ ⌊x⌋₊ := by
  rw [fixedPhiSigmaSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Monotonicity of `varPhiPsiSet` in `x`. -/
theorem varPhiPsiSet_mono_right (g : ℝ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    varPhiPsiSet g x ⊆ varPhiPsiSet g y := by
  intro n hn
  simp only [mem_varPhiPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans (Nat.floor_mono hxy), hn.2.2⟩

/-- Monotonicity of `varPhiPsiSet` in `g`: if `0 < g₁ n ≤ g₂ n` for `1 ≤ n ≤ ⌊x⌋₊`, then
`varPhiPsiSet g₁ x ⊆ varPhiPsiSet g₂ x`. -/
theorem varPhiPsiSet_mono_left {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (hg : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x⌋₊ → 0 < g₁ (n : ℝ) ∧ g₁ (n : ℝ) ≤ g₂ (n : ℝ)) :
    varPhiPsiSet g₁ x ⊆ varPhiPsiSet g₂ x := by
  intro n hn
  simp only [mem_varPhiPsiSet] at hn ⊢
  obtain ⟨hpos, hle⟩ := hg n hn.1 hn.2.1
  exact ⟨hn.1, hn.2.1,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos hle).trans hn.2.2⟩

/-- Cardinality bound `(varPhiPsiSet g x).card ≤ ⌊x⌋₊`. -/
theorem card_varPhiPsiSet_le (g : ℝ → ℝ) (x : ℝ) : (varPhiPsiSet g x).card ≤ ⌊x⌋₊ := by
  rw [varPhiPsiSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Monotonicity of `varPhiSigmaSet` in `x`. -/
theorem varPhiSigmaSet_mono_right (h : ℝ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    varPhiSigmaSet h x ⊆ varPhiSigmaSet h y := by
  intro n hn
  simp only [mem_varPhiSigmaSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans (Nat.floor_mono hxy), hn.2.2⟩

/-- Monotonicity of `varPhiSigmaSet` in `h`: if `0 < h₁ n ≤ h₂ n` for `1 ≤ n ≤ ⌊x⌋₊`, then
`varPhiSigmaSet h₁ x ⊆ varPhiSigmaSet h₂ x`. -/
theorem varPhiSigmaSet_mono_left {h₁ h₂ : ℝ → ℝ} {x : ℝ}
    (hh : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x⌋₊ → 0 < h₁ (n : ℝ) ∧ h₁ (n : ℝ) ≤ h₂ (n : ℝ)) :
    varPhiSigmaSet h₁ x ⊆ varPhiSigmaSet h₂ x := by
  intro n hn
  simp only [mem_varPhiSigmaSet] at hn ⊢
  obtain ⟨hpos, hle⟩ := hh n hn.1 hn.2.1
  exact ⟨hn.1, hn.2.1,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos hle).trans hn.2.2⟩

/-- Cardinality bound `(varPhiSigmaSet h x).card ≤ ⌊x⌋₊`. -/
theorem card_varPhiSigmaSet_le (h : ℝ → ℝ) (x : ℝ) : (varPhiSigmaSet h x).card ≤ ⌊x⌋₊ := by
  rw [varPhiSigmaSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Monotonicity of `smallPsiPsiSet` in `x`. -/
theorem smallPsiPsiSet_mono_right (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    smallPsiPsiSet c x ⊆ smallPsiPsiSet c y := by
  intro n hn
  simp only [mem_smallPsiPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans (Nat.floor_mono hxy), hn.2.2⟩

/-- Monotonicity of `smallPsiPsiSet` in `c`. -/
theorem smallPsiPsiSet_mono_left {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : ℝ) :
    smallPsiPsiSet c₁ x ⊆ smallPsiPsiSet c₂ x := by
  intro n hn
  simp only [mem_smallPsiPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))⟩

/-- Cardinality bound `(smallPsiPsiSet c x).card ≤ ⌊x⌋₊`. -/
theorem card_smallPsiPsiSet_le (c x : ℝ) : (smallPsiPsiSet c x).card ≤ ⌊x⌋₊ := by
  rw [smallPsiPsiSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Monotonicity of `smallPsiSigmaSet` in `x`. -/
theorem smallPsiSigmaSet_mono_right (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    smallPsiSigmaSet c x ⊆ smallPsiSigmaSet c y := by
  intro n hn
  simp only [mem_smallPsiSigmaSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans (Nat.floor_mono hxy), hn.2.2⟩

/-- Monotonicity of `smallPsiSigmaSet` in `c`. -/
theorem smallPsiSigmaSet_mono_left {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : ℝ) :
    smallPsiSigmaSet c₁ x ⊆ smallPsiSigmaSet c₂ x := by
  intro n hn
  simp only [mem_smallPsiSigmaSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))⟩

/-- Cardinality bound `(smallPsiSigmaSet c x).card ≤ ⌊x⌋₊`. -/
theorem card_smallPsiSigmaSet_le (c x : ℝ) : (smallPsiSigmaSet c x).card ≤ ⌊x⌋₊ := by
  rw [smallPsiSigmaSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Monotonicity of `smallIterPsiSet` in `x`. -/
theorem smallIterPsiSet_mono_right (k : ℕ) (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    smallIterPsiSet k c x ⊆ smallIterPsiSet k c y := by
  intro n hn
  simp only [mem_smallIterPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans (Nat.floor_mono hxy), hn.2.2⟩

/-- Monotonicity of `smallIterPsiSet` in `c`. -/
theorem smallIterPsiSet_mono_left (k : ℕ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : ℝ) :
    smallIterPsiSet k c₁ x ⊆ smallIterPsiSet k c₂ x := by
  intro n hn
  simp only [mem_smallIterPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))⟩

/-- Cardinality bound `(smallIterPsiSet k c x).card ≤ ⌊x⌋₊`. -/
theorem card_smallIterPsiSet_le (k : ℕ) (c x : ℝ) : (smallIterPsiSet k c x).card ≤ ⌊x⌋₊ := by
  rw [smallIterPsiSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

end ExceptionalSetsDefs

/-! ### Arithmetic comparisons and Euler-product bounds -/

section ArithmeticComparisons

/-- Pointwise lower bound `n ≤ ψ(n)` for every `n : ℕ`. -/
theorem self_le_dedekindPsi (n : ℕ) : n ≤ ArithmeticFunction.dedekindPsi n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.dedekindPsi_apply]
    have hterm : n = n * ArithmeticFunction.sqfree (n / n) := by
      rw [Nat.div_self (Nat.pos_of_ne_zero hn),
        ArithmeticFunction.isMultiplicative_sqfree.map_one, mul_one]
    exact hterm.trans_le (Finset.single_le_sum
      (f := fun d : ℕ ↦ d * ArithmeticFunction.sqfree (n / d))
      (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn))

/-- Strict positivity `0 < ψ(n)` for `0 < n`. -/
theorem dedekindPsi_pos {n : ℕ} (hn : 0 < n) : 0 < ArithmeticFunction.dedekindPsi n :=
  hn.trans_le (self_le_dedekindPsi n)

/-- Nonzeroness `ψ(n) ≠ 0` for `n ≠ 0`. -/
theorem dedekindPsi_ne_zero {n : ℕ} (hn : n ≠ 0) : ArithmeticFunction.dedekindPsi n ≠ 0 :=
  (dedekindPsi_pos (Nat.pos_of_ne_zero hn)).ne'

/-- Pointwise lower bound `n ≤ σ(n)` for every `n : ℕ`. -/
theorem self_le_sigma_one (n : ℕ) : n ≤ ArithmeticFunction.sigma 1 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ ↦ d)
      (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn)

/-- Pointwise comparison `ψ(n) ≤ σ(n)` for every `n : ℕ`. -/
theorem dedekindPsi_le_sigma_one (n : ℕ) :
    ArithmeticFunction.dedekindPsi n ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.dedekindPsi_apply, ArithmeticFunction.sigma_one_apply]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hsq : ArithmeticFunction.sqfree (n / d) ≤ 1 := by
    rw [ArithmeticFunction.sqfree_eq_ite_squarefree]
    split_ifs <;> decide
  simpa using Nat.mul_le_mul_left d hsq

/-- One-step monotonicity of iterates of `ψ`: `ψ^[k](n) ≤ ψ^[k + 1](n)`. -/
theorem dedekindPsi_iterate_le_succ (k n : ℕ) :
    (ArithmeticFunction.dedekindPsi^[k]) n ≤ (ArithmeticFunction.dedekindPsi^[k + 1]) n := by
  rw [Function.iterate_succ_apply']
  exact self_le_dedekindPsi _

/-- Monotonicity of iterates of `ψ` in the iteration count: for `j ≤ k`,
`ψ^[j](n) ≤ ψ^[k](n)`. -/
theorem dedekindPsi_iterate_mono_left {j k : ℕ} (hjk : j ≤ k) (n : ℕ) :
    (ArithmeticFunction.dedekindPsi^[j]) n ≤ (ArithmeticFunction.dedekindPsi^[k]) n := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (dedekindPsi_iterate_le_succ _ n)

/-- For `2 ≤ k`, `ψ(ψ(n)) ≤ ψ^[k](n)`. -/
theorem dedekindPsi_iterate_two_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ArithmeticFunction.dedekindPsi (ArithmeticFunction.dedekindPsi n) ≤
      (ArithmeticFunction.dedekindPsi^[k]) n :=
  dedekindPsi_iterate_mono_left hk n

/-- For `j ≤ k`, `{1 ≤ n ≤ x : ψ^[k](n) ≤ c * n} ⊆ {1 ≤ n ≤ x : ψ^[j](n) ≤ c * n}`. -/
theorem smallIterPsiSet_anti_left {j k : ℕ} (hjk : j ≤ k) (c x : ℝ) :
    smallIterPsiSet k c x ⊆ smallIterPsiSet j c x := by
  intro n hn
  simp only [mem_smallIterPsiSet] at hn ⊢
  exact ⟨hn.1, hn.2.1, le_trans (by exact_mod_cast dedekindPsi_iterate_mono_left hjk n) hn.2.2⟩

/-- For `2 ≤ k`, the `k`-th iterate exceptional set `{1 ≤ n ≤ x : ψ^[k](n) ≤ c * n}` is
contained in `{1 ≤ n ≤ x : ψ(ψ(n)) ≤ c * n}`. -/
theorem smallIterPsiSet_subset_smallPsiPsiSet {k : ℕ} (hk : 2 ≤ k) (c x : ℝ) :
    smallIterPsiSet k c x ⊆ smallPsiPsiSet c x := by
  rw [← smallIterPsiSet_two]
  exact smallIterPsiSet_anti_left hk c x

/-- If `m ≠ 0` is divisible by every prime `p < y`, then
`(Nat.totient m : ℝ) ≤ (m : ℝ) * ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ))`. -/
theorem totient_le_mul_prod_prime_lt {m : ℕ} (hm : m ≠ 0) {y : ℝ}
    (hdiv : ∀ p : ℕ, p.Prime → (p : ℝ) < y → p ∣ m) :
    (Nat.totient m : ℝ) ≤
      (m : ℝ) * ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) := by
  have htot : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors m)
    simpa [one_div] using hq
  have hsub : Nat.primesBelow ⌈y⌉₊ ⊆ m.primeFactors := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.2, hdiv p hp.2 (Nat.lt_ceil.mp hp.1), hm⟩
  have hterm : ∀ p ∈ m.primeFactors, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    constructor
    · rw [sub_nonneg, div_le_one hp0]; exact hp1
    · linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have hprod_le :
      ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) ≤
        ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hsub]
    have htail_le : ∏ p ∈ m.primeFactors \ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun p hp ↦ (hterm p (Finset.sdiff_subset hp)).1)
        (fun p hp ↦ (hterm p (Finset.sdiff_subset hp)).2)
    have hhead_nonneg : 0 ≤ ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp ↦ (hterm p (hsub hp)).1
    calc
      (∏ p ∈ m.primeFactors \ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ))
          ≤ 1 * ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right htail_le hhead_nonneg
      _ = ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) := one_mul _
  rw [htot]
  exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg m)

/-- If `m ≠ 0` is divisible by every prime `p ≤ z`, then
`(m : ℝ) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ)) ≤ (ArithmeticFunction.dedekindPsi m : ℝ)`. -/
theorem mul_prod_prime_le_dedekindPsi {m : ℕ} (hm : m ≠ 0) {z : ℝ}
    (hdiv : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∣ m) :
    (m : ℝ) * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ)) ≤
      (ArithmeticFunction.dedekindPsi m : ℝ) := by
  have hpsi :
      (ArithmeticFunction.dedekindPsi m : ℝ) =
        (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) :=
    ArithmeticFunction.cast_dedekindPsi_eq_mul_prod_primeFactors hm
  have hsub : Nat.primesLE ⌊z⌋₊ ⊆ m.primeFactors := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff' hp.2.ne_zero).mp hp.1
    exact Nat.mem_primeFactors.mpr ⟨hp.2, hdiv p hp.2 hpz, hm⟩
  have hprod_le :
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ)) ≤
        ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hsub]
    have htail_ge : 1 ≤ ∏ p ∈ m.primeFactors \ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ)) :=
      Finset.one_le_prod₀ fun p _ ↦ by
        have hpos : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
    have hhead_nonneg : 0 ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p _ ↦ by positivity
    calc
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ))
          = 1 * ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ)) := (one_mul _).symm
      _ ≤ (∏ p ∈ m.primeFactors \ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ))) *
            ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 + 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right htail_ge hhead_nonneg
  rw [hpsi]
  exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg m)

end ArithmeticComparisons

/-! ### Concrete sanity checks and Soundararajan's counterexample -/

section Benchmarks

private lemma dedekindPsi_39270_eq : ArithmeticFunction.dedekindPsi 39270 = 2 ^ 9 * 3 ^ 5 := by
  have hmul : ArithmeticFunction.dedekindPsi (2 * (3 * (5 * (7 * (11 * 17))))) =
      ArithmeticFunction.dedekindPsi 2 * (ArithmeticFunction.dedekindPsi 3 *
        (ArithmeticFunction.dedekindPsi 5 * (ArithmeticFunction.dedekindPsi 7 *
          (ArithmeticFunction.dedekindPsi 11 * ArithmeticFunction.dedekindPsi 17)))) := by
    have hm := ArithmeticFunction.isMultiplicative_dedekindPsi
    have h2 : Nat.Coprime 2 (3 * (5 * (7 * (11 * 17)))) := by decide
    have h3 : Nat.Coprime 3 (5 * (7 * (11 * 17))) := by decide
    have h5 : Nat.Coprime 5 (7 * (11 * 17)) := by decide
    have h7 : Nat.Coprime 7 (11 * 17) := by decide
    have h11 : Nat.Coprime 11 17 := by decide
    rw [hm.map_mul_of_coprime h2, hm.map_mul_of_coprime h3, hm.map_mul_of_coprime h5,
      hm.map_mul_of_coprime h7, hm.map_mul_of_coprime h11]
  have h2 : ArithmeticFunction.dedekindPsi 2 = 3 :=
    ArithmeticFunction.dedekindPsi_apply_prime (by decide)
  have h3 : ArithmeticFunction.dedekindPsi 3 = 4 :=
    ArithmeticFunction.dedekindPsi_apply_prime (by decide)
  have h5 : ArithmeticFunction.dedekindPsi 5 = 6 :=
    ArithmeticFunction.dedekindPsi_apply_prime (by decide)
  have h7 : ArithmeticFunction.dedekindPsi 7 = 8 :=
    ArithmeticFunction.dedekindPsi_apply_prime (by decide)
  have h11 : ArithmeticFunction.dedekindPsi 11 = 12 :=
    ArithmeticFunction.dedekindPsi_apply_prime (by decide)
  have h17 : ArithmeticFunction.dedekindPsi 17 = 18 :=
    ArithmeticFunction.dedekindPsi_apply_prime (by decide)
  rw [show (39270 : ℕ) = 2 * (3 * (5 * (7 * (11 * 17)))) by norm_num, hmul,
    h2, h3, h5, h7, h11, h17]
  norm_num

/-- Soundararajan's counterexample (`n = 39270`) to Sándor's conjecture `φ(ψ(n)) ≤ n`:
`39270 < φ(ψ(39270))` (specifically `ψ(39270) = 2^9 * 3^5` and `φ(ψ(39270)) = 41472`). -/
theorem soundararajan_counterexample :
    39270 < Nat.totient (ArithmeticFunction.dedekindPsi 39270) := by
  have hcop : Nat.Coprime (2 ^ 9) (3 ^ 5) :=
    Nat.Coprime.pow 9 5 (by decide : Nat.Coprime 2 3)
  have htot2 : Nat.totient (2 ^ 9) = 2 ^ 8 * (2 - 1) :=
    Nat.totient_prime_pow_succ Nat.prime_two 8
  have htot3 : Nat.totient (3 ^ 5) = 3 ^ 4 * (3 - 1) :=
    Nat.totient_prime_pow_succ Nat.prime_three 4
  rw [dedekindPsi_39270_eq, Nat.totient_mul hcop, htot2, htot3]
  norm_num

/-- Membership witness for Soundararajan's counterexample: `39270 ∈ fixedPhiPsiSet 1 39270`. -/
theorem mem_fixedPhiPsiSet_one_39270 : 39270 ∈ fixedPhiPsiSet 1 39270 := by
  rw [mem_fixedPhiPsiSet]
  refine ⟨by norm_num, Nat.le_floor (by norm_num), ?_⟩
  rw [one_mul]
  exact_mod_cast soundararajan_counterexample.le

/-- Negative benchmark at `n = 6`: `φ(ψ(6)) = 4 < 6`, so `6 ∉ fixedPhiPsiSet 1 6`. -/
theorem six_notMem_fixedPhiPsiSet_one : 6 ∉ fixedPhiPsiSet 1 6 := by
  rw [mem_fixedPhiPsiSet]
  have h6 : ArithmeticFunction.dedekindPsi 6 = 12 := by
    have hm := ArithmeticFunction.isMultiplicative_dedekindPsi
    have h2 : ArithmeticFunction.dedekindPsi 2 = 3 :=
      ArithmeticFunction.dedekindPsi_apply_prime (by decide)
    have h3 : ArithmeticFunction.dedekindPsi 3 = 4 :=
      ArithmeticFunction.dedekindPsi_apply_prime (by decide)
    rw [show (6 : ℕ) = 2 * 3 by norm_num, hm.map_mul_of_coprime (by decide), h2, h3]
    norm_num
  have htot : Nat.totient 12 = 4 := by decide
  intro ⟨_, _, hle⟩
  rw [h6, htot, one_mul] at hle
  norm_num at hle

/-- Negative benchmark at `n = 6`: `φ(σ(6)) = 4 < 6`, so `6 ∉ fixedPhiSigmaSet 1 6`. -/
theorem six_notMem_fixedPhiSigmaSet_one : 6 ∉ fixedPhiSigmaSet 1 6 := by
  rw [mem_fixedPhiSigmaSet]
  have h6 : ArithmeticFunction.sigma 1 6 = 12 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide
  have htot : Nat.totient 12 = 4 := by decide
  intro ⟨_, _, hle⟩
  rw [h6, htot, one_mul] at hle
  norm_num at hle

/-- Boundary check: `fixedPhiPsiSet c x` is empty when `x < 1`. -/
theorem fixedPhiPsiSet_eq_empty_of_lt_one (c : ℝ) {x : ℝ} (hx : x < 1) :
    fixedPhiPsiSet c x = ∅ := by
  ext n
  simp only [mem_fixedPhiPsiSet, Finset.notMem_empty, iff_false, not_and]
  intro hn1 hnle
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  omega

/-- Concrete sanity check for `nonDivPsiCount`: `nonDivPsiCount 2 1 = 1` (witnessed by `n = 1`). -/
theorem nonDivPsiCount_two_one : nonDivPsiCount 2 1 = 1 := by
  rw [nonDivPsiCount_def]
  have hfl : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
  have h1 : ArithmeticFunction.dedekindPsi 1 = 1 :=
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_one
  simp [hfl, Finset.Icc_self, Finset.filter_singleton, h1]

end Benchmarks

end Papers.arxiv_2608_19972
