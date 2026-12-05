module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Sao, "Fast Evaluation of Truncated
   Neumann Series by Low-Product Radix Kernels", arXiv:2602.11843v1,
   https://arxiv.org/abs/2602.11843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.GeomSum

/-!
# Core Definitions for Low-Product Radix Kernels

Core definitions and API lemmas for Piyush Sao's paper *Fast Evaluation of Truncated Neumann
Series by Low-Product Radix Kernels* (`arXiv:2602.11843v1`).

## Main declarations

- `neumannSeries`: the truncated Neumann series $S_k(A) = \sum_{j=0}^{k-1} A^j$ (also $T_m(B)$).
- `IsApproxRadixKernel`: Definition 5.1 (`def:approxkernel`), $(1 - z) f(z) = 1 + O(z^m)$.
- `IsExactRadixKernel`: approximate radix-$m$ kernel with zero spillover.
- `errorMap`: Definition 5.2 (`def:errormap`), $E(z) = 1 - (1 - z) f(z)$.
- `radixSumLift`: Definition 5.4 (`def:radixsum`), $f(z) \cdot f(E(z))$.
- `iterErrorMap`, `iterPoly`: $n$-fold error map $E^{[n]}$ and accumulated polynomial $P_n$.
- `generalRadixIter`, `iterApproxInv`, `iterResidual`: general radix-kernel iteration `(6)`.
- `MulChain`, `PolyEvalCircuit`, `HasMulCost`, `minMulCost`: non-scalar multiplication circuits
  and minimum product count $\mu(f)$.
- `asympCoeff`: asymptotic product-count coefficient $C / \log_2 m$.
-/

public section

namespace Papers.arxiv_2602_11843

open scoped Polynomial
open Polynomial Finset

/-! ### Truncated Neumann Series and Exact Kernels -/

/-- The truncated Neumann series $S_k(a) = \sum_{j=0}^{k-1} a^j$ (also written $T_k(a)$ when
used as a radix-$k$ kernel). -/
def neumannSeries {A : Type*} [Semiring A] (k : ℕ) (a : A) : A :=
  ∑ j ∈ Finset.range k, a ^ j

/-- Unfolding lemma for `neumannSeries`. -/
theorem neumannSeries_def {A : Type*} [Semiring A] (k : ℕ) (a : A) :
    neumannSeries k a = ∑ j ∈ Finset.range k, a ^ j := by rfl

@[simp]
theorem neumannSeries_zero {A : Type*} [Semiring A] (a : A) :
    neumannSeries 0 a = 0 := by
  simp [neumannSeries]

@[simp]
theorem neumannSeries_one {A : Type*} [Semiring A] (a : A) :
    neumannSeries 1 a = 1 := by
  simp [neumannSeries]

theorem neumannSeries_succ {A : Type*} [Semiring A] (k : ℕ) (a : A) :
    neumannSeries (k + 1) a = neumannSeries k a + a ^ k := by
  simp [neumannSeries, Finset.sum_range_succ]

theorem neumannSeries_succ' {A : Type*} [Semiring A] (k : ℕ) (a : A) :
    neumannSeries (k + 1) a = 1 + a * neumannSeries k a := by
  simp [neumannSeries, Finset.sum_range_succ', Finset.mul_sum, pow_succ', add_comm]

theorem map_neumannSeries {A B : Type*} [Semiring A] [Semiring B]
    (φ : A →+* B) (k : ℕ) (a : A) :
    φ (neumannSeries k a) = neumannSeries k (φ a) := by
  simp [neumannSeries, map_sum, map_pow]

@[simp]
theorem aeval_neumannSeries_X {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (k : ℕ) (a : A) :
    Polynomial.aeval a (neumannSeries k (X : R[X])) = neumannSeries k a := by
  simp [neumannSeries, map_sum, map_pow]

@[simp]
theorem neumannSeries_X_coeff {R : Type*} [Semiring R] (k j : ℕ) :
    (neumannSeries k (X : R[X])).coeff j = if j < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [neumannSeries_succ, coeff_add, ih, coeff_X_pow]
    by_cases hjk : j < k
    · have hjk' : j < k + 1 := Nat.lt_succ_of_lt hjk
      have hne : j ≠ k := Nat.ne_of_lt hjk
      simp [hjk, hjk', hne]
    · by_cases heq : j = k
      · subst heq
        simp
      · have hnot : ¬ j < k + 1 := by omega
        simp [hjk, heq, hnot]

theorem neumannSeries_X_natDegree {R : Type*} [Semiring R] [Nontrivial R]
    {m : ℕ} (hm : 1 ≤ m) :
    (neumannSeries m (X : R[X])).natDegree = m - 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [neumannSeries_X_coeff]
    have hnot : ¬ j < m := by omega
    simp [hnot]
  · apply le_natDegree_of_ne_zero
    rw [neumannSeries_X_coeff]
    have hlt : m - 1 < m := by omega
    simp [hlt]

theorem neumannSeries_X_ne_zero {R : Type*} [Semiring R] [Nontrivial R]
    {m : ℕ} (hm : 1 ≤ m) :
    neumannSeries m (X : R[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : R[X] => p.coeff 0) h
  simp [neumannSeries_X_coeff] at h0
  omega

/-! ### Approximate Radix Kernels, Error Map, and Radix-Kernel Summation -/

/-- Definition 5.2 (`def:errormap`): given a polynomial $f$, the error map is
$E(z) = 1 - (1 - z) f(z)$. -/
noncomputable def errorMap {R : Type*} [CommRing R] (f : R[X]) : R[X] :=
  1 - (1 - X) * f

/-- Unfolding lemma for `errorMap`. -/
theorem errorMap_def {R : Type*} [CommRing R] (f : R[X]) :
    errorMap f = 1 - (1 - X) * f := by rfl

theorem one_sub_errorMap {R : Type*} [CommRing R] (f : R[X]) :
    1 - errorMap f = (1 - X) * f := by
  simp [errorMap]

/-- Definition 5.1 (`def:approxkernel`): $f \in R[z]$ is an approximate radix-$m$ kernel if
$(1 - z) f(z) = 1 + O(z^m)$, formalized as $X^m \mid 1 - (1 - X) f$. -/
def IsApproxRadixKernel {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) : Prop :=
  X ^ m ∣ errorMap f

theorem isApproxRadixKernel_iff {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) :
    IsApproxRadixKernel m f ↔ X ^ m ∣ 1 - (1 - X) * f := by rfl

theorem isApproxRadixKernel_iff_dvd_errorMap {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) :
    IsApproxRadixKernel m f ↔ X ^ m ∣ errorMap f := by rfl

/-- Characterization of approximate radix-$m$ kernels by prefix coefficients:
$f$ is an approximate radix-$m$ kernel iff its coefficients of degree $< m$ all equal $1$. -/
theorem isApproxRadixKernel_iff_coeff {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) :
    IsApproxRadixKernel m f ↔ ∀ j < m, f.coeff j = 1 := by
  rw [isApproxRadixKernel_iff_dvd_errorMap, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h j hj
    induction j with
    | zero =>
      have h0 := h 0 hj
      rw [errorMap, sub_mul, one_mul, coeff_sub, coeff_one, ite_eq_left rfl, coeff_sub,
        coeff_X_mul_zero, sub_zero] at h0
      exact (sub_eq_zero.mp h0).symm
    | succ k ih =>
      have hk := h (k + 1) hj
      have hprev := ih (Nat.lt_trans (Nat.lt_succ_self k) hj)
      rw [errorMap, sub_mul, one_mul, coeff_sub, coeff_one] at hk
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, neg_eq_zero, coeff_sub, coeff_X_mul,
        sub_eq_zero] at hk
      rw [hk, hprev]
  · intro h j hj
    cases j with
    | zero =>
      have h0 := h 0 hj
      rw [errorMap, sub_mul, one_mul, coeff_sub, coeff_one, ite_eq_left rfl, coeff_sub,
        coeff_X_mul_zero, sub_zero, h0, sub_self]
    | succ k =>
      have hk1 := h (k + 1) hj
      have hk0 := h k (Nat.lt_trans (Nat.lt_succ_self k) hj)
      rw [errorMap, sub_mul, one_mul, coeff_sub, coeff_one]
      simp [coeff_X_mul, hk1, hk0]

/-- An exact radix-$m$ kernel is an approximate radix-$m$ kernel with zero spillover
(all coefficients of degree $\ge m$ vanish). -/
def IsExactRadixKernel {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) : Prop :=
  IsApproxRadixKernel m f ∧ ∀ j, m ≤ j → f.coeff j = 0

theorem isExactRadixKernel_iff {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) :
    IsExactRadixKernel m f ↔ IsApproxRadixKernel m f ∧ ∀ j, m ≤ j → f.coeff j = 0 := by rfl

/-- An exact radix-$m$ kernel coincides with $T_m(X) = \sum_{j=0}^{m-1} X^j$. -/
theorem isExactRadixKernel_iff_eq_neumannSeries {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) :
    IsExactRadixKernel m f ↔ f = neumannSeries m (X : R[X]) := by
  rw [isExactRadixKernel_iff, isApproxRadixKernel_iff_coeff]
  constructor
  · rintro ⟨hlow, hhigh⟩
    ext j
    rw [neumannSeries_X_coeff]
    split_ifs with hj
    · exact hlow j hj
    · exact hhigh j (Nat.le_of_not_lt hj)
  · rintro rfl
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simp [neumannSeries_X_coeff, hj]
    · have hnot : ¬ j < m := Nat.not_lt.mpr hj
      simp [neumannSeries_X_coeff, hnot]

theorem isExactRadixKernel_neumannSeries {R : Type*} [CommRing R] (m : ℕ) :
    IsExactRadixKernel m (neumannSeries m (X : R[X])) :=
  (isExactRadixKernel_iff_eq_neumannSeries m _).mpr rfl

theorem isApproxRadixKernel_neumannSeries {R : Type*} [CommRing R] (m : ℕ) :
    IsApproxRadixKernel m (neumannSeries m (X : R[X])) :=
  (isExactRadixKernel_neumannSeries m).1

/-- Definition 5.4 (`def:radixsum`): one lift of the general radix-kernel summation produces
$f(z) \cdot f(E(z)) = f(z) \cdot f(1 - (1 - z) f(z))$. -/
noncomputable def radixSumLift {R : Type*} [CommRing R] (f : R[X]) : R[X] :=
  f * f.comp (errorMap f)

/-- Unfolding lemma for `radixSumLift`. -/
theorem radixSumLift_def {R : Type*} [CommRing R] (f : R[X]) :
    radixSumLift f = f * f.comp (errorMap f) := by rfl

/-! ### Iterated Error Map and Matrix Iteration -/

/-- The $n$-fold composition of a polynomial $E$ with itself:
$E^{[0]}(z) = z$, $E^{[n+1]}(z) = E(E^{[n]}(z))$. -/
noncomputable def polyIterComp {R : Type*} [CommRing R] (E : R[X]) : ℕ → R[X]
  | 0 => X
  | n + 1 => E.comp (polyIterComp E n)

@[simp]
theorem polyIterComp_zero {R : Type*} [CommRing R] (E : R[X]) :
    polyIterComp E 0 = X := by rfl

@[simp]
theorem polyIterComp_succ {R : Type*} [CommRing R] (E : R[X]) (n : ℕ) :
    polyIterComp E (n + 1) = E.comp (polyIterComp E n) := by rfl

theorem polyIterComp_one {R : Type*} [CommRing R] (E : R[X]) :
    polyIterComp E 1 = E := by
  simp [polyIterComp]

theorem polyIterComp_eq_iterate {R : Type*} [CommRing R] (E : R[X]) (n : ℕ) :
    polyIterComp E n = (E.comp ·)^[n] X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polyIterComp_succ, ih, Function.iterate_succ_apply']

/-- The $n$-fold iterated error map $E^{[n]}$ associated with a kernel polynomial $f$. -/
noncomputable def iterErrorMap {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) : R[X] :=
  polyIterComp (errorMap f) n

theorem iterErrorMap_def {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    iterErrorMap f n = polyIterComp (errorMap f) n := by rfl

@[simp]
theorem iterErrorMap_zero {R : Type*} [CommRing R] (f : R[X]) :
    iterErrorMap f 0 = X := by rfl

@[simp]
theorem iterErrorMap_succ {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    iterErrorMap f (n + 1) = (errorMap f).comp (iterErrorMap f n) := by rfl

/-- The accumulated polynomial $P_n$ corresponding to the approximate inverse $Y_n = P_n(A)$
in iteration `(6)`: $P_0 = 1$, $P_{n+1} = P_n \cdot f(E^{[n]})$. -/
noncomputable def iterPoly {R : Type*} [CommRing R] (f : R[X]) : ℕ → R[X]
  | 0 => 1
  | n + 1 => iterPoly f n * f.comp (iterErrorMap f n)

@[simp]
theorem iterPoly_zero {R : Type*} [CommRing R] (f : R[X]) :
    iterPoly f 0 = 1 := by rfl

@[simp]
theorem iterPoly_succ {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    iterPoly f (n + 1) = iterPoly f n * f.comp (iterErrorMap f n) := by rfl

/-- The general radix-kernel iteration `(6)` (`eq:generalradix`) in an $R$-algebra $A$
(such as `Matrix n n ℝ`): starting from $(Y_0, R_0) = (1, a)$ with $M = 1 - a$,
$Y_{n+1} = Y_n \cdot f(R_n)$ and $R_{n+1} = 1 - M \cdot Y_{n+1}$. -/
noncomputable def generalRadixIter {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) : ℕ → A × A
  | 0 => (1, a)
  | n + 1 =>
    let st := generalRadixIter f a n
    let yNext := st.1 * Polynomial.aeval st.2 f
    (yNext, 1 - (1 - a) * yNext)

/-- The approximate inverse iterate $Y_n$ of iteration `(6)`. -/
noncomputable def iterApproxInv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) (n : ℕ) : A :=
  (generalRadixIter f a n).1

/-- The residual iterate $R_n$ of iteration `(6)`. -/
noncomputable def iterResidual {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) (n : ℕ) : A :=
  (generalRadixIter f a n).2

@[simp]
theorem iterApproxInv_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) :
    iterApproxInv f a 0 = 1 := by rfl

@[simp]
theorem iterResidual_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) :
    iterResidual f a 0 = a := by rfl

@[simp]
theorem iterApproxInv_succ {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) (n : ℕ) :
    iterApproxInv f a (n + 1) = iterApproxInv f a n * Polynomial.aeval (iterResidual f a n) f := by
  rfl

@[simp]
theorem iterResidual_succ {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) (n : ℕ) :
    iterResidual f a (n + 1) = 1 - (1 - a) * iterApproxInv f a (n + 1) := by
  rfl

theorem iterResidual_eq_one_sub {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) (n : ℕ) :
    iterResidual f a n = 1 - (1 - a) * iterApproxInv f a n := by
  cases n with
  | zero => simp
  | succ n => rfl

/-! ### Non-Scalar Multiplication Circuits and Product Complexity -/

/-- A straight-line chain of $p$ non-scalar multiplications starting from the basis $\{1, X\}$.
At step $k+1$, the new basis element is the product of two $R$-linear combinations of the
existing $k + 2$ basis elements. -/
inductive MulChain (R : Type*) [CommRing R] : ℕ → Type _ where
  | base : MulChain R 0
  | mul {p : ℕ} (prev : MulChain R p) (left right : Fin (p + 2) → R) : MulChain R (p + 1)

/-- Evaluate a multiplication chain in $R[X]$, yielding $p + 2$ basis polynomials. -/
noncomputable def evalChain {R : Type*} [CommRing R] : {p : ℕ} → MulChain R p → Fin (p + 2) → R[X]
  | 0, .base => ![1, X]
  | _ + 1, .mul prev l r =>
    let b := evalChain prev
    Fin.snoc b ((∑ i, C (l i) * b i) * (∑ i, C (r i) * b i))

/-- Evaluate a multiplication chain in an $R$-algebra $A$ at $x \in A$, using exactly $p$
non-scalar multiplications in $A$. -/
def evalChainAlg {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x : A) :
    {p : ℕ} → MulChain R p → Fin (p + 2) → A
  | 0, .base => ![1, x]
  | _ + 1, .mul prev l r =>
    let b := evalChainAlg x prev
    Fin.snoc b ((∑ i, l i • b i) * (∑ i, r i • b i))

@[simp]
theorem evalChain_base {R : Type*} [CommRing R] :
    evalChain (MulChain.base (R := R)) = ![1, X] := by rfl

@[simp]
theorem evalChain_mul {R : Type*} [CommRing R] {p : ℕ} (prev : MulChain R p)
    (l r : Fin (p + 2) → R) :
    evalChain (MulChain.mul prev l r) =
      Fin.snoc (evalChain prev)
        ((∑ i, C (l i) * evalChain prev i) * (∑ i, C (r i) * evalChain prev i)) := by rfl

@[simp]
theorem evalChainAlg_base {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x : A) :
    evalChainAlg x (MulChain.base (R := R)) = ![1, x] := by rfl

@[simp]
theorem evalChainAlg_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x : A)
    {p : ℕ} (prev : MulChain R p) (l r : Fin (p + 2) → R) :
    evalChainAlg x (MulChain.mul prev l r) =
      Fin.snoc (evalChainAlg x prev)
        ((∑ i, l i • evalChainAlg x prev i) * (∑ i, r i • evalChainAlg x prev i)) := by rfl

/-- Evaluating a multiplication chain in an $R$-algebra agrees with `Polynomial.aeval`. -/
theorem evalChainAlg_eq_aeval {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x : A) {p : ℕ} (c : MulChain R p) (i : Fin (p + 2)) :
    evalChainAlg x c i = Polynomial.aeval x (evalChain c i) := by
  induction c with
  | base =>
    fin_cases i <;> simp [evalChain, evalChainAlg]
  | @mul p prev l r ih =>
    simp only [evalChain_mul, evalChainAlg_mul]
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, map_mul, map_sum, ih, Algebra.smul_def]
    · intro j
      simp [Fin.snoc_castSucc, ih j]

/-- A straight-line polynomial evaluation circuit using $p$ non-scalar multiplications:
a `MulChain R p` together with output linear-combination weights over the $p + 2$ basis elements. -/
structure PolyEvalCircuit (R : Type*) [CommRing R] (p : ℕ) where
  /-- The underlying chain of $p$ non-scalar multiplications. -/
  chain : MulChain R p
  /-- Linear combination weights producing the output polynomial from the $p + 2$ basis elements. -/
  out : Fin (p + 2) → R

/-- The polynomial computed by a $p$-multiplication circuit. -/
noncomputable def evalCircuit {R : Type*} [CommRing R] {p : ℕ} (c : PolyEvalCircuit R p) : R[X] :=
  ∑ i, C (c.out i) * evalChain c.chain i

/-- Direct algebra evaluation of a $p$-multiplication circuit using $p$ algebra products. -/
def evalCircuitAlg {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {p : ℕ}
    (c : PolyEvalCircuit R p) (x : A) : A :=
  ∑ i, c.out i • evalChainAlg x c.chain i

theorem evalCircuit_def {R : Type*} [CommRing R] {p : ℕ} (c : PolyEvalCircuit R p) :
    evalCircuit c = ∑ i, C (c.out i) * evalChain c.chain i := by rfl

theorem evalCircuitAlg_def {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {p : ℕ}
    (c : PolyEvalCircuit R p) (x : A) :
    evalCircuitAlg c x = ∑ i, c.out i • evalChainAlg x c.chain i := by rfl

/-- Evaluating a circuit in any $R$-algebra equals `Polynomial.aeval` of its polynomial. -/
theorem evalCircuitAlg_eq_aeval {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {p : ℕ} (c : PolyEvalCircuit R p) (x : A) :
    evalCircuitAlg c x = Polynomial.aeval x (evalCircuit c) := by
  simp [evalCircuit, evalCircuitAlg, map_sum, evalChainAlg_eq_aeval, Algebra.smul_def]

/-- `HasMulCost p f` asserts that polynomial $f \in R[X]$ can be evaluated by a straight-line
circuit using $p$ non-scalar multiplications. -/
def HasMulCost {R : Type*} [CommRing R] (p : ℕ) (f : R[X]) : Prop :=
  ∃ c : PolyEvalCircuit R p, evalCircuit c = f

theorem hasMulCost_iff {R : Type*} [CommRing R] (p : ℕ) (f : R[X]) :
    HasMulCost p f ↔ ∃ c : PolyEvalCircuit R p, evalCircuit c = f := by rfl

/-- The minimum number of non-scalar multiplications $\mu(f)$ required to evaluate $f \in R[X]$.
For $T_m(X)$, this is $\mu_m$. -/
noncomputable def minMulCost {R : Type*} [CommRing R] (f : R[X]) : ℕ :=
  sInf {p : ℕ | HasMulCost p f}

theorem minMulCost_def {R : Type*} [CommRing R] (f : R[X]) :
    minMulCost f = sInf {p : ℕ | HasMulCost p f} := by rfl

/-- Any upper bound `HasMulCost p f` bounds `minMulCost f ≤ p`. -/
theorem minMulCost_le_of_hasMulCost {R : Type*} [CommRing R] {p : ℕ} {f : R[X]}
    (h : HasMulCost p f) :
    minMulCost f ≤ p :=
  Nat.sInf_le h

/-- If every circuit computing $f$ uses at least $b$ products, and at least one circuit exists,
then $b \le \mu(f)$. -/
theorem le_minMulCost_of_forall {R : Type*} [CommRing R] {b : ℕ} {f : R[X]}
    (hne : ∃ p, HasMulCost p f) (hle : ∀ p, HasMulCost p f → b ≤ p) :
    b ≤ minMulCost f :=
  le_csInf hne hle

/-- The asymptotic product-count coefficient $C / \log_2 m$ (matrix products per $\log_2 k$)
for a radix-$m$ scheme with per-step cost $C$. -/
noncomputable def asympCoeff (m cost : ℕ) : ℝ :=
  (cost : ℝ) / Real.logb 2 (m : ℝ)

theorem asympCoeff_def (m cost : ℕ) :
    asympCoeff m cost = (cost : ℝ) / Real.logb 2 (m : ℝ) := by rfl

end Papers.arxiv_2602_11843

end
