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

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_11843.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Background Results for Low-Product Radix Kernels

Formalizes the background identities, convergence, optimal naive radix analysis, degree-doubling
lower bounds, and quinary (radix-5) kernel construction from Section 2 (`src/preliminaries.tex`)
and Appendix A.1 (`src/appendixcoeffs.tex`) of Piyush Sao, *Fast Evaluation of Truncated Neumann
Series by Low-Product Radix Kernels* (`arXiv:2602.11843v1`), using standard Lean axioms.

## Main declarations

- `neumannSeries_mul`, `neumannSeries_two_mul`, `neumannSeries_three_mul`, `neumannSeries_pow`:
  block concatenation and iterated radix-$m$ splitting identities.
- `neumannSeries_mul_one_sub`, `one_sub_mul_neumannSeries`, `errorMap_neumannSeries`:
  telescoping geometric-series identities and exact kernel error map.
- `tendsto_neumannSeries_of_norm_lt_one`: convergence of $S_k(a)$ to $(1 - a)^{-1}$ when
  $\|a\| < 1$.
- `exp_div_logb_two_le`, `asympCoeff_two_two`, `asympCoeff_four_four`,
  `asympCoeff_three_three_bounds`, `naive_asympCoeff_three_lt`: continuous and integer optimality
  of radix $3$ among naive splitting methods.
- `evalChain_natDegree_le`, `evalCircuit_natDegree_le`,
  `clog_sub_one_le_minMulCost_neumannSeries`, `two_le_minMulCost_radix5`,
  `three_le_minMulCost_radix9`, `four_le_minMulCost_radix15`:
  degree-doubling lower bounds on multiplication complexity $\mu_m$.
- `quinary_kernel_eq`, `quinaryCircuit`, `evalCircuit_quinaryCircuit`, `minMulCost_radix2`,
  `minMulCost_radix3`, `minMulCost_radix5`, `asympCoeff_quinary_bounds`,
  `asympCoeff_quinary_lt_ternary`: Gustafsson et al.'s quinary kernel and its exact optimality.
-/

public section

namespace Papers.arxiv_2602_11843

open scoped Polynomial
open Polynomial Finset

/-! ### Block Concatenation and Splitting Identities -/

/-- Additive block decomposition of the truncated Neumann series:
$S_{k + n}(a) = S_k(a) + S_n(a) \cdot a^k$. -/
theorem neumannSeries_add {A : Type*} [Semiring A] (k n : ℕ) (a : A) :
    neumannSeries (k + n) a = neumannSeries k a + neumannSeries n a * a ^ k := by
  rw [neumannSeries_def, neumannSeries_def, neumannSeries_def, Finset.sum_range_add,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm, pow_add]

/-- Block concatenation identity: $S_{mn}(a) = S_n(a) \cdot T_m(a^n)$ in any semiring. -/
theorem neumannSeries_mul {A : Type*} [Semiring A] (m n : ℕ) (a : A) :
    neumannSeries (m * n) a = neumannSeries n a * neumannSeries m (a ^ n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, neumannSeries_add, ih, neumannSeries_succ, mul_add, ← pow_mul, mul_comm n m]

/-- Binary splitting identity: $S_{2n}(a) = S_n(a) \cdot (1 + a^n)$. -/
theorem neumannSeries_two_mul {A : Type*} [Semiring A] (n : ℕ) (a : A) :
    neumannSeries (2 * n) a = neumannSeries n a * (1 + a ^ n) := by
  rw [neumannSeries_mul, neumannSeries_succ, neumannSeries_one, pow_one]

/-- Ternary splitting identity: $S_{3n}(a) = S_n(a) \cdot (1 + a^n + a^{2n})$. -/
theorem neumannSeries_three_mul {A : Type*} [Semiring A] (n : ℕ) (a : A) :
    neumannSeries (3 * n) a = neumannSeries n a * (1 + a ^ n + a ^ (2 * n)) := by
  rw [neumannSeries_mul, neumannSeries_succ, neumannSeries_succ, neumannSeries_one, pow_one,
    ← pow_mul, mul_comm n 2]

/-- Inductive radix-$m$ splitting step: $S_{m^{t+1}}(a) = S_{m^t}(a) \cdot T_m(a^{m^t})$. -/
theorem neumannSeries_pow_succ {A : Type*} [Semiring A] (m t : ℕ) (a : A) :
    neumannSeries (m ^ (t + 1)) a = neumannSeries (m ^ t) a * neumannSeries m (a ^ (m ^ t)) := by
  rw [pow_succ', neumannSeries_mul]

/-- Iterated radix-$m$ product formula in a commutative semiring:
$S_{m^t}(a) = \prod_{i=0}^{t-1} T_m(a^{m^i})$. -/
theorem neumannSeries_pow {A : Type*} [CommSemiring A] (m t : ℕ) (a : A) :
    neumannSeries (m ^ t) a = ∏ i ∈ Finset.range t, neumannSeries m (a ^ (m ^ i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [neumannSeries_pow_succ, ih, Finset.prod_range_succ]

/-! ### Telescoping Identities -/

/-- Right telescoping geometric-series identity: $T_m(b) (1 - b) = 1 - b^m$. -/
theorem neumannSeries_mul_one_sub {A : Type*} [Ring A] (m : ℕ) (b : A) :
    neumannSeries m b * (1 - b) = 1 - b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [neumannSeries_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ, sub_add_sub_cancel]

/-- Left telescoping geometric-series identity: $(1 - b) T_m(b) = 1 - b^m$. -/
theorem one_sub_mul_neumannSeries {A : Type*} [Ring A] (m : ℕ) (b : A) :
    (1 - b) * neumannSeries m b = 1 - b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [neumannSeries_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]

/-- The error map of the exact radix-$m$ kernel $T_m(X)$ is $X^m$. -/
theorem errorMap_neumannSeries {R : Type*} [CommRing R] (m : ℕ) :
    errorMap (neumannSeries m (X : R[X])) = X ^ m := by
  rw [errorMap_def, one_sub_mul_neumannSeries, sub_sub_cancel]

/-! ### Neumann Series Convergence -/

/-- In any complete normed ring, if $\|a\| < 1$, then the truncated Neumann series $S_k(a)$
converges to $(1 - a)^{-1}$ as $k \to \infty$. -/
theorem tendsto_neumannSeries_of_norm_lt_one {A : Type*} [NormedRing A] [CompleteSpace A]
    {a : A} (ha : ‖a‖ < 1) :
    Filter.Tendsto (fun k => neumannSeries k a) Filter.atTop (nhds ((Units.oneSub a ha).inv)) := by
  have hsum : HasSum (fun j : ℕ => a ^ j) (Units.oneSub a ha).inv :=
    (summable_geometric_of_norm_lt_one ha).hasSum
  simpa [neumannSeries_def] using hsum.tendsto_sum_nat

/-! ### Optimal Radix for Naive Splitting -/

/-- Continuous optimality of radix $e$: $x / \log_2 x$ is minimized over $x > 1$ at $x = e$. -/
theorem exp_div_logb_two_le {x : ℝ} (hx : 1 < x) :
    Real.exp 1 / Real.logb 2 (Real.exp 1) ≤ x / Real.logb 2 x := by
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_bound : Real.log x ≤ x / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 he)
    rw [Real.log_div hx0.ne' he.ne', Real.log_exp] at h1
    linarith
  have hmul : Real.exp 1 * Real.log x ≤ x := by
    have h2 := mul_le_mul_of_nonneg_left hlog_bound he.le
    rwa [mul_div_cancel₀ _ he.ne'] at h2
  rw [Real.logb, Real.logb, Real.log_exp, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  rw [le_div_iff₀ hlogx]
  calc
    Real.exp 1 * Real.log 2 * Real.log x = (Real.exp 1 * Real.log x) * Real.log 2 := by ring
    _ ≤ x * Real.log 2 := mul_le_mul_of_nonneg_right hmul hlog2.le

/-- Naive binary splitting has asymptotic coefficient $2 / \log_2 2 = 2$. -/
theorem asympCoeff_two_two : asympCoeff 2 2 = 2 := by
  rw [asympCoeff_def]
  norm_num [Real.logb_self_eq_one]

/-- Naive radix-4 splitting has asymptotic coefficient $4 / \log_2 4 = 2$. -/
theorem asympCoeff_four_four : asympCoeff 4 4 = 2 := by
  rw [asympCoeff_def]
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  norm_num [h4]

/-- Naive ternary splitting has asymptotic coefficient $3 / \log_2 3 \in (1.89, 1.90)$. -/
theorem asympCoeff_three_three_bounds :
    (1.89 : ℝ) < asympCoeff 3 3 ∧ asympCoeff 3 3 < 1.90 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.logb 2 3 := div_pos hlog3 hlog2
  rw [asympCoeff_def]
  push_cast
  constructor
  · rw [lt_div_iff₀ hlogb, Real.logb, mul_div_assoc', div_lt_iff₀ hlog2]
    have hpow : (3 : ℝ) ^ (63 : ℕ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [div_lt_iff₀ hlogb, Real.logb, mul_div_assoc', lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (30 : ℕ) < (3 : ℝ) ^ (19 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

private lemma nat_cube_lt_three_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 3 < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 3 ≤ 3 * k ^ 3 := by
      have hk2 : 4 * k ^ 2 ≤ k ^ 3 := by nlinarith
      nlinarith
    calc
      (k + 1) ^ 3 ≤ 3 * k ^ 3 := hstep
      _ < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (k + 1) := by ring

/-- Integer optimality of ternary splitting: among all integer radices $m \ge 2$ with $m \ne 3$,
$3 / \log_2 3 < m / \log_2 m$. -/
theorem naive_asympCoeff_three_lt {m : ℕ} (hm : 2 ≤ m) (hne : m ≠ 3) :
    asympCoeff 3 3 < asympCoeff m m := by
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm_real
  have hpow_nat : m ^ 3 < 3 ^ m := by
    by_cases h2 : m = 2
    · subst h2; norm_num
    · exact nat_cube_lt_three_pow (by omega)
  have hpow : ((m : ℝ) ^ (3 : ℕ)) < (3 : ℝ) ^ m := by exact_mod_cast hpow_nat
  have hlog : 3 * Real.log (m : ℝ) < (m : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    simpa using h
  rw [asympCoeff_def, asympCoeff_def]
  push_cast
  rw [Real.logb, Real.logb, div_div_eq_mul_div, div_div_eq_mul_div,
    div_lt_div_iff₀ hlog3 hlogm]
  have hmul := mul_lt_mul_of_pos_right hlog hlog2
  linarith

/-! ### Degree-Doubling Lower Bound -/

private lemma natDegree_linear_comb_le {R : Type*} [CommRing R] {k d : ℕ}
    (w : Fin k → R) (b : Fin k → R[X]) (hb : ∀ i, (b i).natDegree ≤ d) :
    (∑ i, C (w i) * b i).natDegree ≤ d := by
  classical
  have hgen : ∀ s : Finset (Fin k), (∑ i ∈ s, C (w i) * b i).natDegree ≤ d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (le_trans (Polynomial.natDegree_C_mul_le (w a) (b a)) (hb a)) ih)
  exact hgen Finset.univ

/-- Each basis polynomial produced by a $p$-multiplication chain has degree at most $2^p$. -/
theorem evalChain_natDegree_le {R : Type*} [CommRing R] {p : ℕ} (c : MulChain R p)
    (i : Fin (p + 2)) :
    (evalChain c i).natDegree ≤ 2 ^ p := by
  induction c with
  | base =>
    rw [evalChain_base, pow_zero]
    fin_cases i
    · simp
    · simpa using Polynomial.natDegree_X_le (R := R)
  | @mul p prev l r ih =>
    rw [evalChain_mul]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      have hl := natDegree_linear_comb_le l (evalChain prev) ih
      have hr := natDegree_linear_comb_le r (evalChain prev) ih
      calc
        ((∑ j, C (l j) * evalChain prev j) * (∑ j, C (r j) * evalChain prev j)).natDegree
            ≤ (∑ j, C (l j) * evalChain prev j).natDegree +
              (∑ j, C (r j) * evalChain prev j).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 2 ^ p + 2 ^ p := Nat.add_le_add hl hr
        _ = 2 ^ (p + 1) := by ring
    · intro j
      rw [Fin.snoc_castSucc]
      exact le_trans (ih j) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ p))

/-- Any polynomial computed by a $p$-multiplication circuit has degree at most $2^p$. -/
theorem evalCircuit_natDegree_le {R : Type*} [CommRing R] {p : ℕ} (c : PolyEvalCircuit R p) :
    (evalCircuit c).natDegree ≤ 2 ^ p := by
  rw [evalCircuit_def]
  exact natDegree_linear_comb_le c.out (evalChain c.chain) (evalChain_natDegree_le c.chain)

/-- Degree-doubling bound: if $f$ can be evaluated with $p$ non-scalar multiplications, then
$\deg f \le 2^p$. -/
theorem natDegree_le_two_pow_of_hasMulCost {R : Type*} [CommRing R] {p : ℕ} {f : R[X]}
    (h : HasMulCost p f) :
    f.natDegree ≤ 2 ^ p := by
  rcases (hasMulCost_iff p f).mp h with ⟨c, rfl⟩
  exact evalCircuit_natDegree_le c

/-- Logarithmic lower bound on multiplication cost: $\lceil \log_2(\deg f) \rceil \le p$. -/
theorem clog_natDegree_le_of_hasMulCost {R : Type*} [CommRing R] {p : ℕ} {f : R[X]}
    (h : HasMulCost p f) :
    Nat.clog 2 f.natDegree ≤ p :=
  (Nat.clog_le_iff_le_pow (by norm_num)).mpr (natDegree_le_two_pow_of_hasMulCost h)

private def powChain (R : Type*) [CommRing R] : (p : ℕ) → MulChain R p
  | 0 => MulChain.base
  | p + 1 =>
    MulChain.mul (powChain R p)
      (fun i => if i = ⟨1, by omega⟩ then 1 else 0)
      (fun i => if i = Fin.last (p + 1) then 1 else 0)

private lemma evalChain_powChain {R : Type*} [CommRing R] (p : ℕ) (i : Fin (p + 2)) :
    evalChain (powChain R p) i = (X : R[X]) ^ (i : ℕ) := by
  induction p with
  | zero =>
    rw [powChain, evalChain_base]
    fin_cases i <;> simp
  | succ p ih =>
    rw [powChain, evalChain_mul]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      have hL : (∑ j : Fin (p + 2),
          C (if j = ⟨1, by omega⟩ then (1 : R) else 0) * evalChain (powChain R p) j) = X := by
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (p + 2))]
        · simp [ih]
        · intro j _ hj
          rw [ite_eq_right_iff.mpr (fun h => absurd h hj), map_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hR : (∑ j : Fin (p + 2),
          C (if j = Fin.last (p + 1) then (1 : R) else 0) * evalChain (powChain R p) j) =
          X ^ (p + 1) := by
        rw [Finset.sum_eq_single (Fin.last (p + 1))]
        · simp [ih]
        · intro j _ hj
          rw [ite_eq_right_iff.mpr (fun h => absurd h hj), map_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hL, hR, ← pow_succ']
      rfl
    · intro j
      rw [Fin.snoc_castSucc, ih j]
      rfl

/-- Naive evaluation computes $T_m(X)$ using $m - 2$ non-scalar multiplications (with $0$ products
for $m \le 2$). -/
theorem hasMulCost_neumannSeries_sub_two {R : Type*} [CommRing R] (m : ℕ) :
    HasMulCost (m - 2) (neumannSeries m (X : R[X])) := by
  cases m with
  | zero =>
    refine (hasMulCost_iff 0 _).mpr ⟨⟨MulChain.base, ![0, 0]⟩, ?_⟩
    simp [evalCircuit_def, Fin.sum_univ_two]
  | succ m =>
    cases m with
    | zero =>
      refine (hasMulCost_iff 0 _).mpr ⟨⟨MulChain.base, ![1, 0]⟩, ?_⟩
      simp [evalCircuit_def, Fin.sum_univ_two]
    | succ k =>
      have hk : k + 1 + 1 - 2 = k := by omega
      rw [hk]
      refine (hasMulCost_iff k _).mpr ⟨⟨powChain R k, fun _ => 1⟩, ?_⟩
      rw [evalCircuit_def, neumannSeries_def]
      simp_rw [map_one, one_mul, evalChain_powChain]
      rw [Fin.sum_univ_eq_sum_range (fun j => (X : R[X]) ^ j) (k + 2)]

/-- Existence of a finite multiplication circuit for $T_m(X)$. -/
theorem hasMulCost_neumannSeries_naive {R : Type*} [CommRing R] (m : ℕ) :
    ∃ p, HasMulCost p (neumannSeries m (X : R[X])) :=
  ⟨m - 2, hasMulCost_neumannSeries_sub_two m⟩

/-- General degree-doubling lower bound on the radix-$m$ kernel cost:
$\lceil \log_2(m - 1) \rceil \le \mu_m$. -/
theorem clog_sub_one_le_minMulCost_neumannSeries {R : Type*} [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 (m - 1) ≤ minMulCost (neumannSeries m (X : R[X])) := by
  apply le_minMulCost_of_forall (hasMulCost_neumannSeries_naive m)
  intro p hp
  rw [← neumannSeries_X_natDegree (R := R) hm]
  exact clog_natDegree_le_of_hasMulCost hp

/-- Lower bound $\mu_5 \ge 2$ for the radix-5 kernel. -/
theorem two_le_minMulCost_radix5 {R : Type*} [CommRing R] [Nontrivial R] :
    2 ≤ minMulCost (neumannSeries 5 (X : R[X])) := by
  have h := clog_sub_one_le_minMulCost_neumannSeries (R := R) (m := 5) (by norm_num)
  have hc : Nat.clog 2 4 = 2 := by
    simpa using Nat.clog_pow 2 2 (by norm_num)
  simpa [hc] using h

/-- Lower bound $\mu_9 \ge 3$ for the radix-9 kernel. -/
theorem three_le_minMulCost_radix9 {R : Type*} [CommRing R] [Nontrivial R] :
    3 ≤ minMulCost (neumannSeries 9 (X : R[X])) := by
  have h := clog_sub_one_le_minMulCost_neumannSeries (R := R) (m := 9) (by norm_num)
  have hc : Nat.clog 2 8 = 3 := by
    simpa using Nat.clog_pow 2 3 (by norm_num)
  simpa [hc] using h

/-- Lower bound $\mu_{15} \ge 4$ for the radix-15 kernel. -/
theorem four_le_minMulCost_radix15 {R : Type*} [CommRing R] [Nontrivial R] :
    4 ≤ minMulCost (neumannSeries 15 (X : R[X])) := by
  have h := clog_sub_one_le_minMulCost_neumannSeries (R := R) (m := 15) (by norm_num)
  have h4 : 4 ≤ Nat.clog 2 14 := by
    by_contra hlt
    have hle : Nat.clog 2 14 ≤ 3 := by omega
    have hpow := (Nat.clog_le_iff_le_pow (by norm_num)).mp hle
    norm_num at hpow
  exact le_trans h4 h

/-! ### Prior Work: Quinary (Radix-5) Kernel -/

/-- Auxiliary product identity in the quinary kernel: with $U = B^2$, $U(B + U) = B^3 + B^4$. -/
theorem quinary_V_eq {A : Type*} [Ring A] (B : A) :
    let U := B ^ 2
    U * (B + U) = B ^ 3 + B ^ 4 := by
  intro U
  dsimp only [U]
  rw [mul_add, ← pow_succ, ← pow_add]

/-- Algebraic correctness of the quinary (radix-5) kernel in any ring:
with $U = B^2$ and $V = U(B + U)$, $1 + B + U + V = T_5(B)$. -/
theorem quinary_kernel_eq {A : Type*} [Ring A] (B : A) :
    let U := B ^ 2
    let V := U * (B + U)
    1 + B + U + V = neumannSeries 5 B := by
  intro U V
  dsimp only [U, V]
  rw [quinary_V_eq, neumannSeries_succ, neumannSeries_succ, neumannSeries_succ,
    neumannSeries_succ, neumannSeries_one, pow_one]
  abel

/-- Explicit 2-product straight-line circuit evaluating the quinary kernel $T_5(X)$. -/
def quinaryCircuit (R : Type*) [CommRing R] : PolyEvalCircuit R 2 where
  chain :=
    let c1 : MulChain R 1 := MulChain.mul MulChain.base ![0, 1] ![0, 1]
    MulChain.mul c1 ![0, 0, 1] ![0, 1, 1]
  out := ![1, 1, 1, 1]

/-- The quinary 2-product circuit evaluates to $T_5(X)$. -/
theorem evalCircuit_quinaryCircuit {R : Type*} [CommRing R] :
    evalCircuit (quinaryCircuit R) = neumannSeries 5 (X : R[X]) := by
  rw [evalCircuit_def, ← quinary_kernel_eq (X : R[X])]
  simp [quinaryCircuit, Fin.sum_univ_succ, Fin.snoc, add_assoc, mul_add, pow_two]

/-- Exact optimality for radix 2: $\mu_2 = 0$. -/
theorem minMulCost_radix2 {R : Type*} [CommRing R] :
    minMulCost (neumannSeries 2 (X : R[X])) = 0 :=
  Nat.eq_zero_of_le_zero (minMulCost_le_of_hasMulCost (hasMulCost_neumannSeries_sub_two 2))

/-- Exact optimality for radix 3: $\mu_3 = 1$. -/
theorem minMulCost_radix3 {R : Type*} [CommRing R] [Nontrivial R] :
    minMulCost (neumannSeries 3 (X : R[X])) = 1 := by
  apply le_antisymm
  · exact minMulCost_le_of_hasMulCost (hasMulCost_neumannSeries_sub_two 3)
  · have h := clog_sub_one_le_minMulCost_neumannSeries (R := R) (m := 3) (by norm_num)
    have hc : Nat.clog 2 2 = 1 := by
      simpa using Nat.clog_pow 2 1 (by norm_num)
    simpa [hc] using h

/-- Exact optimality of the quinary kernel: $\mu_5 = 2$. -/
theorem minMulCost_radix5 {R : Type*} [CommRing R] [Nontrivial R] :
    minMulCost (neumannSeries 5 (X : R[X])) = 2 := by
  apply le_antisymm
  · exact minMulCost_le_of_hasMulCost
      ((hasMulCost_iff 2 _).mpr ⟨quinaryCircuit R, evalCircuit_quinaryCircuit⟩)
  · exact two_le_minMulCost_radix5

/-- Quinary asymptotic coefficient bounds: $4 / \log_2 5 \in (1.72, 1.73)$. -/
theorem asympCoeff_quinary_bounds :
    (1.72 : ℝ) < asympCoeff 5 4 ∧ asympCoeff 5 4 < 1.73 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.logb 2 5 := div_pos hlog5 hlog2
  rw [asympCoeff_def]
  push_cast
  constructor
  · rw [lt_div_iff₀ hlogb, Real.logb, mul_div_assoc', div_lt_iff₀ hlog2]
    have hpow : (5 : ℝ) ^ (43 : ℕ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [div_lt_iff₀ hlogb, Real.logb, mul_div_assoc', lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (37 : ℕ) < (5 : ℝ) ^ (16 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- The quinary scheme improves on naive ternary splitting: $4 / \log_2 5 < 3 / \log_2 3$. -/
theorem asympCoeff_quinary_lt_ternary : asympCoeff 5 4 < asympCoeff 3 3 := by
  linarith [asympCoeff_quinary_bounds.2, asympCoeff_three_three_bounds.1]

end Papers.arxiv_2602_11843

end
