module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Neve, Alexey Pokrovskiy, Andrey
   Shapiro, "Range of Clique Counts in Graphs", arXiv:2609.21739,
   https://arxiv.org/abs/2609.21739. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Interval Sequences, Mixed-Radix Decomposition, and Asymptotic Bounds

This file formalizes the arithmetic and asymptotic infrastructure used to glue base graphs into
$n$-vertex graphs with pairwise distinct clique counts under standard Lean axioms:

1. **Core clique size** (`coreCliqueSize`): the shared core size
   $m = n - \lfloor 4 \ln(2) \log_2^3(n) \rfloor + 8$.
2. **Greedy interval sequence** (`maxStepExp`, `intervalSeq`, `numIntervals`): the recursively
   constructed sequence $0 = a_0 < a_1 < \dots < a_w$ with step sizes $2^{\ell_i}$ where $\ell_i$
   is the largest positive integer satisfying $a_i + (\ell_i + 3) 2^{\ell_i} \le m$, stopping at
   the first index $w$ with $a_w > m - 8$.
3. **Mixed-radix coordinate decomposition** (`mixedRadixCoord`): existence, uniqueness, and
   modular separation for the representation $x - 1 = \sum_{i < w} 2^{a_i} (x_i - 1)$ with
   $x_i \in [1, 2^{2^{\ell_i}}]$ on $[1, 2^{a_w}]$.
4. **Relaxed real recurrence and vertex-count asymptotics** (`relaxedStepPow`, `relaxedStepExp`,
   `relaxedSeq`, `relaxedNumIntervals`, `numIntervals_le_relaxedNumIntervals`,
   `eventually_vertexCount_le`): comparison with the continuous relaxation
   $b_i + (2 \log_2 m) 2^{\ell'_i} = m$, the upper bound $w \le 2 \ln(2) \log_2^2(m) - 1$, and
   the eventual bound $m + 2 \sum_{i < w} \ell_i \le n$.

## Main declarations

* `Papers.arxiv_2609_21739.coreCliqueSize`
* `Papers.arxiv_2609_21739.maxStepExp`
* `Papers.arxiv_2609_21739.intervalSeq`
* `Papers.arxiv_2609_21739.numIntervals`
* `Papers.arxiv_2609_21739.mixedRadixCoord`
* `Papers.arxiv_2609_21739.exists_lt_mixedRadixCoord_ne_and_sum_ne`
* `Papers.arxiv_2609_21739.relaxedSeq`
* `Papers.arxiv_2609_21739.relaxedNumIntervals`
* `Papers.arxiv_2609_21739.numIntervals_le_relaxedNumIntervals`
* `Papers.arxiv_2609_21739.eventually_vertexCount_le`
* `Papers.arxiv_2609_21739.eventually_four_log_two_logb_cube_le_six_rpow`
* `Papers.arxiv_2609_21739.eventually_two_rpow_le_two_pow_coreCliqueSize`

## Source correspondence

* Core parameter $m$, greedy sequence $(a_i, \ell_i)$, and mixed-radix representation: Section 4,
  proof of the technical theorem, equation `(eqTH1)` and Claim 4.1.1 (`clm:injection`).
* Relaxed sequence $(b_i, \ell'_i)$, comparison $w \le w'$, bound $w \le 2 \ln(2) \log_2^2(m) - 1$,
  and total vertex bound $N \le n$: Section 4, Claim 4.1.2 (`clm:wwprime_reln`) and lines 426–437.
* Asymptotic comparison $4 \ln(2) \log_2^3(n) \le 6 n^{5/6}$: Section 1, Theorems 1.1 and 1.2.
-/

public section

namespace Papers.arxiv_2609_21739

/-! ### Core clique parameter -/

/-- The core clique size $m = n - \lfloor 4 \ln(2) \log_2^3(n) \rfloor + 8$ used in the iterated
clique-sum construction on $n$ vertices. -/
noncomputable def coreCliqueSize (n : ℕ) : ℕ :=
  n - ⌊4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3⌋₊ + 8

lemma coreCliqueSize_def (n : ℕ) :
    coreCliqueSize n = n - ⌊4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3⌋₊ + 8 := by
  rfl

/-- The core clique size is always at least $8$. -/
lemma eight_le_coreCliqueSize (n : ℕ) : 8 ≤ coreCliqueSize n := by
  exact Nat.le_add_left 8 _

/-! ### Greedy step exponents and interval endpoints -/

/-- Largest positive integer $\ell \le m$ satisfying $a + (\ell + 3) 2^\ell \le m$ (or $0$ if none
exists). -/
def maxStepExp (m a : ℕ) : ℕ :=
  Nat.findGreatest (fun ℓ ↦ 1 ≤ ℓ ∧ a + (ℓ + 3) * 2 ^ ℓ ≤ m) m

lemma maxStepExp_def (m a : ℕ) :
    maxStepExp m a = Nat.findGreatest (fun ℓ ↦ 1 ≤ ℓ ∧ a + (ℓ + 3) * 2 ^ ℓ ≤ m) m := by
  rfl

/-- Whenever $8 \le m$ and $a \le m - 8$, the exponent $\ell = 1$ is admissible, so
`maxStepExp m a` is at least $1$. -/
lemma one_le_maxStepExp {m a : ℕ} (hm : 8 ≤ m) (ha : a ≤ m - 8) :
    1 ≤ maxStepExp m a := by
  rw [maxStepExp_def]
  refine Nat.le_findGreatest (by omega) ⟨le_rfl, ?_⟩
  omega

/-- Whenever $8 \le m$ and $a \le m - 8$, the greedy exponent $\ell = \mathrm{maxStepExp}(m, a)$
satisfies $a + (\ell + 3) 2^\ell \le m$. -/
lemma maxStepExp_spec {m a : ℕ} (hm : 8 ≤ m) (ha : a ≤ m - 8) :
    a + (maxStepExp m a + 3) * 2 ^ maxStepExp m a ≤ m := by
  have hpos : maxStepExp m a ≠ 0 := by
    have h1 := one_le_maxStepExp hm ha
    omega
  exact (Nat.findGreatest_of_ne_zero (maxStepExp_def m a).symm hpos).2

/-- Maximality of `maxStepExp m a` implies that $\ell + 1$ violates the step inequality:
$m < a + (\ell + 4) 2^{\ell + 1}$. -/
lemma maxStepExp_gt_m (m a : ℕ) :
    m < a + (maxStepExp m a + 4) * 2 ^ (maxStepExp m a + 1) := by
  by_cases hlt : maxStepExp m a < m
  · have hk : Nat.findGreatest (fun ℓ ↦ 1 ≤ ℓ ∧ a + (ℓ + 3) * 2 ^ ℓ ≤ m) m <
        maxStepExp m a + 1 := by
      rw [← maxStepExp_def]
      omega
    have hnot := Nat.findGreatest_is_greatest hk (Nat.succ_le_of_lt hlt)
    have h1 : 1 ≤ maxStepExp m a + 1 := by omega
    have hle : ¬ (a + (maxStepExp m a + 4) * 2 ^ (maxStepExp m a + 1) ≤ m) := by
      intro h
      apply hnot
      refine ⟨h1, ?_⟩
      have heq : maxStepExp m a + 1 + 3 = maxStepExp m a + 4 := by omega
      rwa [heq]
    omega
  · have hmle : m ≤ maxStepExp m a := by omega
    have hpow : m < 2 ^ (maxStepExp m a + 1) :=
      lt_of_le_of_lt hmle (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega)))
    have hmul : 1 * 2 ^ (maxStepExp m a + 1) ≤
        (maxStepExp m a + 4) * 2 ^ (maxStepExp m a + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- For $8 \le m$, the greedy step exponent satisfies $\mathrm{maxStepExp}(m, a) \le \log_2(m)$. -/
lemma maxStepExp_le_logb {m a : ℕ} (hm : 8 ≤ m) :
    (maxStepExp m a : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  by_cases hzero : maxStepExp m a = 0
  · rw [hzero, Nat.cast_zero]
    exact Real.logb_nonneg (by norm_num) hm1
  · have hspec := (Nat.findGreatest_of_ne_zero (maxStepExp_def m a).symm hzero).2
    have hpow_nat : 2 ^ maxStepExp m a ≤ m := by
      have hmul : 1 * 2 ^ maxStepExp m a ≤ (maxStepExp m a + 3) * 2 ^ maxStepExp m a :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow : (2 : ℝ) ^ (maxStepExp m a : ℝ) ≤ (m : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_nat
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).2 hpow

private lemma nine_le_of_seventeen_lt_logb {m : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    9 ≤ m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, Real.logb_zero] at hm17
    linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hrpow : (2 : ℝ) ^ (17 : ℝ) < (m : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) hm_pos).mp hm17
    have h9 : (9 : ℝ) < (m : ℝ) := by
      calc (9 : ℝ) < (2 : ℝ) ^ (17 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ (17 : ℝ) := (Real.rpow_natCast 2 17).symm
        _ < (m : ℝ) := hrpow
    exact_mod_cast h9.le

private lemma eight_le_of_seventeen_lt_logb {m : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    8 ≤ m :=
  Nat.le_trans (by decide) (nine_le_of_seventeen_lt_logb hm17)

/-- When $\log_2(m) > 17$, the greedy step exponent satisfies
$\mathrm{maxStepExp}(m, a) \le \log_2(m) - 4$. Indeed, $\ell > \log_2(m) - 4$ would force
$(\ell + 3) 2^\ell > 16 \cdot (m / 16) = m$. -/
lemma maxStepExp_le_logb_sub_four {m a : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    (maxStepExp m a : ℝ) ≤ Real.logb 2 (m : ℝ) - 4 := by
  by_cases hzero : maxStepExp m a = 0
  · rw [hzero, Nat.cast_zero]
    linarith
  · have hm8 : 8 ≤ m := eight_le_of_seventeen_lt_logb hm17
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hspec : ((maxStepExp m a : ℝ) + 3) * (2 : ℝ) ^ (maxStepExp m a : ℝ) ≤ (m : ℝ) := by
      have hnat := (Nat.findGreatest_of_ne_zero (maxStepExp_def m a).symm hzero).2
      have hle : (maxStepExp m a + 3) * 2 ^ maxStepExp m a ≤ m := by omega
      rw [Real.rpow_natCast]
      exact_mod_cast hle
    by_contra! hgt
    have hpow : (m : ℝ) / 16 < (2 : ℝ) ^ (maxStepExp m a : ℝ) := by
      have hsub : (2 : ℝ) ^ (Real.logb 2 (m : ℝ) - 4) = (m : ℝ) / 16 := by
        rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hm_pos]
        norm_num
      rw [← hsub]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hgt
    have hcoef : 16 < (maxStepExp m a : ℝ) + 3 := by linarith
    have hmul : 16 * ((m : ℝ) / 16) <
        ((maxStepExp m a : ℝ) + 3) * (2 : ℝ) ^ (maxStepExp m a : ℝ) :=
      mul_lt_mul'' hcoef hpow (by positivity) (by positivity)
    linarith

/-- Greedy sequence of interval endpoints $a_0, a_1, \dots$, starting at $a_0 = 0$ with recurrence
$a_{i + 1} = a_i + 2^{\mathrm{maxStepExp}(m, a_i)}$. -/
def intervalSeq (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => intervalSeq m i + 2 ^ maxStepExp m (intervalSeq m i)

@[simp, grind =]
lemma intervalSeq_zero (m : ℕ) : intervalSeq m 0 = 0 := by
  rfl

@[simp, grind =]
lemma intervalSeq_succ (m i : ℕ) :
    intervalSeq m (i + 1) = intervalSeq m i + 2 ^ maxStepExp m (intervalSeq m i) := by
  rfl

private lemma intervalSeq_strictMono (m : ℕ) : StrictMono (intervalSeq m) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [intervalSeq_succ]
    have hpow : 1 ≤ 2 ^ maxStepExp m (intervalSeq m i) := Nat.one_le_two_pow
    omega

/-- For $8 \le m$, the greedy sequence `intervalSeq m` eventually exceeds $m - 8$. -/
lemma exists_gt_sub_eight_intervalSeq {m : ℕ} (hm : 8 ≤ m) :
    ∃ w, m - 8 < intervalSeq m w := by
  by_contra! hle
  have hbound : ∀ k, 2 * k ≤ intervalSeq m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ maxStepExp m (intervalSeq m k) := one_le_maxStepExp hm (hle k)
      have h2 : 2 ^ 1 ≤ 2 ^ maxStepExp m (intervalSeq m k) := Nat.pow_le_pow_right (by omega) h1
      rw [intervalSeq_succ]
      omega
  have hm_bound := hbound m
  have hm_le := hle m
  omega

/-- Number of greedy intervals $w$: the smallest index at which `intervalSeq m w` exceeds $m - 8$
(and $0$ when $m < 8$). -/
noncomputable def numIntervals (m : ℕ) : ℕ :=
  if hm : 8 ≤ m then Nat.find (exists_gt_sub_eight_intervalSeq hm) else 0

lemma numIntervals_def (m : ℕ) :
    numIntervals m = if hm : 8 ≤ m then Nat.find (exists_gt_sub_eight_intervalSeq hm) else 0 := by
  rfl

/-- When $8 \le m$, the greedy stopping index `numIntervals m` satisfies
$m - 8 < \mathrm{intervalSeq}(m, \mathrm{numIntervals}(m))$. -/
lemma sub_eight_lt_intervalSeq_numIntervals {m : ℕ} (hm : 8 ≤ m) :
    m - 8 < intervalSeq m (numIntervals m) := by
  rw [numIntervals_def]
  split_ifs
  exact Nat.find_spec (exists_gt_sub_eight_intervalSeq hm)

/-- Every index $i < \mathrm{numIntervals}(m)$ satisfies $\mathrm{intervalSeq}(m, i) \le m - 8$. -/
lemma intervalSeq_le_sub_eight_of_lt {m i : ℕ} (hm : 8 ≤ m) (hi : i < numIntervals m) :
    intervalSeq m i ≤ m - 8 := by
  rw [numIntervals_def] at hi
  split_ifs at hi
  exact Nat.le_of_not_lt (Nat.find_min (exists_gt_sub_eight_intervalSeq hm) hi)

/-- For $8 \le m$, at least one greedy interval is used ($1 \le \mathrm{numIntervals}(m)$). -/
lemma one_le_numIntervals {m : ℕ} (hm : 8 ≤ m) : 1 ≤ numIntervals m := by
  have hlt := sub_eight_lt_intervalSeq_numIntervals hm
  by_contra! h0
  have heq : numIntervals m = 0 := by omega
  rw [heq, intervalSeq_zero] at hlt
  omega

/-- The greedy sequence `intervalSeq m` is strictly increasing on
$[0, \mathrm{numIntervals}(m)]$. -/
lemma intervalSeq_strictMonoOn {m : ℕ} (hm : 8 ≤ m) :
    StrictMonoOn (intervalSeq m) (Set.Iic (numIntervals m)) := by
  intro i hi j hj hij
  have hpos := one_le_numIntervals hm
  have hlt := (intervalSeq_strictMono m) hij
  omega

/-! ### Mixed-radix decomposition and modular separation -/

/-- The $i$-th mixed-radix coordinate $x_i \in [1, 2^{2^{\ell_i}}]$ in the expansion
$x - 1 = \sum_{i < w} 2^{a_i} (x_i - 1)$, where $a_{i + 1} - a_i = 2^{\ell_i}$. -/
def mixedRadixCoord (m x i : ℕ) : ℕ :=
  ((x - 1) / 2 ^ intervalSeq m i) % 2 ^ 2 ^ maxStepExp m (intervalSeq m i) + 1

lemma mixedRadixCoord_def (m x i : ℕ) :
    mixedRadixCoord m x i =
      ((x - 1) / 2 ^ intervalSeq m i) % 2 ^ 2 ^ maxStepExp m (intervalSeq m i) + 1 := by
  rfl

/-- Every mixed-radix coordinate lies in $[1, 2^{2^{\ell_i}}]$. -/
lemma mixedRadixCoord_mem_Icc (m x i : ℕ) :
    mixedRadixCoord m x i ∈ Set.Icc 1 (2 ^ 2 ^ maxStepExp m (intervalSeq m i)) := by
  rw [Set.mem_Icc, mixedRadixCoord_def]
  have hlt : ((x - 1) / 2 ^ intervalSeq m i) % 2 ^ 2 ^ maxStepExp m (intervalSeq m i) <
      2 ^ 2 ^ maxStepExp m (intervalSeq m i) :=
    Nat.mod_lt _ (by positivity)
  omega

private lemma sum_mixedRadixCoord_add_div (m x w : ℕ) :
    (∑ i ∈ Finset.range w, 2 ^ intervalSeq m i * (mixedRadixCoord m x i - 1)) +
      2 ^ intervalSeq m w * ((x - 1) / 2 ^ intervalSeq m w) = x - 1 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep :
        2 ^ intervalSeq m w * (mixedRadixCoord m x w - 1) +
          2 ^ intervalSeq m (w + 1) * ((x - 1) / 2 ^ intervalSeq m (w + 1)) =
          2 ^ intervalSeq m w * ((x - 1) / 2 ^ intervalSeq m w) := by
      set q := (x - 1) / 2 ^ intervalSeq m w
      set B := 2 ^ 2 ^ maxStepExp m (intervalSeq m w)
      have hcoord : mixedRadixCoord m x w - 1 = q % B := by
        rw [mixedRadixCoord_def]
        exact Nat.add_sub_cancel _ 1
      have hpow : 2 ^ intervalSeq m (w + 1) = 2 ^ intervalSeq m w * B := by
        rw [intervalSeq_succ, pow_add]
      have hdiv : (x - 1) / 2 ^ intervalSeq m (w + 1) = q / B := by
        rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [hcoord, hdiv, hpow]
      calc 2 ^ intervalSeq m w * (q % B) + 2 ^ intervalSeq m w * B * (q / B)
          = 2 ^ intervalSeq m w * (q % B + B * (q / B)) := by ring
        _ = 2 ^ intervalSeq m w * q := by rw [Nat.mod_add_div]
    rw [hstep, ih]

/-- For every $x \in [1, 2^{a_w}]$ where $w = \mathrm{numIntervals}(m)$, the mixed-radix
coordinates reconstruct $x - 1 = \sum_{i < w} 2^{a_i} (x_i - 1)$. -/
lemma sub_one_eq_sum_mixedRadixCoord {m x : ℕ}
    (hx : x ∈ Set.Icc 1 (2 ^ intervalSeq m (numIntervals m))) :
    x - 1 = ∑ i ∈ Finset.range (numIntervals m),
      2 ^ intervalSeq m i * (mixedRadixCoord m x i - 1) := by
  have hlt : x - 1 < 2 ^ intervalSeq m (numIntervals m) := by
    have hx1 := hx.1
    have hx2 := hx.2
    omega
  have hdiv : (x - 1) / 2 ^ intervalSeq m (numIntervals m) = 0 := Nat.div_eq_of_lt hlt
  have htel := sum_mixedRadixCoord_add_div m x (numIntervals m)
  rw [hdiv, mul_zero, add_zero] at htel
  exact htel.symm

private lemma sum_intervalSeq_lt_pow {m k : ℕ} {z : ℕ → ℕ}
    (hz : ∀ i < k, z i ∈ Set.Icc 1 (2 ^ 2 ^ maxStepExp m (intervalSeq m i))) :
    ∑ i ∈ Finset.range k, 2 ^ intervalSeq m i * (z i - 1) < 2 ^ intervalSeq m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, intervalSeq_succ, pow_add]
    have ih' := ih fun i hi ↦ hz i (Nat.lt_succ_of_lt hi)
    have hzk := (hz k (Nat.lt_succ_self k)).2
    have hzk_lt : z k - 1 < 2 ^ 2 ^ maxStepExp m (intervalSeq m k) := by
      have hz1 := (hz k (Nat.lt_succ_self k)).1
      omega
    have hmul : 2 ^ intervalSeq m k * (z k - 1) + 2 ^ intervalSeq m k ≤
        2 ^ intervalSeq m k * 2 ^ 2 ^ maxStepExp m (intervalSeq m k) := by
      calc 2 ^ intervalSeq m k * (z k - 1) + 2 ^ intervalSeq m k
          = 2 ^ intervalSeq m k * ((z k - 1) + 1) := by ring
        _ ≤ 2 ^ intervalSeq m k * 2 ^ 2 ^ maxStepExp m (intervalSeq m k) :=
          Nat.mul_le_mul_left _ hzk_lt
    omega

/-- Uniqueness of the mixed-radix coordinates: any tuple $z_i \in [1, 2^{2^{\ell_i}}]$ satisfying
$x - 1 = \sum_{i < w} 2^{a_i} (z_i - 1)$ agrees with `mixedRadixCoord m x` on $[0, w)$. -/
lemma eq_mixedRadixCoord_of_sum_eq {m x : ℕ} {z : ℕ → ℕ}
    (hz : ∀ i < numIntervals m,
      z i ∈ Set.Icc 1 (2 ^ 2 ^ maxStepExp m (intervalSeq m i)))
    (hsum : x - 1 = ∑ i ∈ Finset.range (numIntervals m),
      2 ^ intervalSeq m i * (z i - 1))
    {i : ℕ} (hi : i < numIntervals m) :
    z i = mixedRadixCoord m x i := by
  set w := numIntervals m
  set a := intervalSeq m i
  set B := 2 ^ 2 ^ maxStepExp m a
  have hsplit : ∑ j ∈ Finset.range w, 2 ^ intervalSeq m j * (z j - 1) =
      (∑ j ∈ Finset.range i, 2 ^ intervalSeq m j * (z j - 1)) +
      2 ^ a * (z i - 1) +
      ∑ j ∈ Finset.Ico (i + 1) w, 2 ^ intervalSeq m j * (z j - 1) := by
    rw [← Finset.sum_range_add_sum_Ico (fun j ↦ 2 ^ intervalSeq m j * (z j - 1)) (Nat.le_of_lt hi),
      Finset.sum_eq_sum_Ico_succ_bot hi (fun j ↦ 2 ^ intervalSeq m j * (z j - 1)), add_assoc]
  have htail : ∃ Q, ∑ j ∈ Finset.Ico (i + 1) w, 2 ^ intervalSeq m j * (z j - 1) =
      (2 ^ a * B) * Q := by
    refine ⟨∑ j ∈ Finset.Ico (i + 1) w,
      2 ^ (intervalSeq m j - intervalSeq m (i + 1)) * (z j - 1), ?_⟩
    have hpow : 2 ^ a * B = 2 ^ intervalSeq m (i + 1) := by
      rw [intervalSeq_succ, pow_add]
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hmono : intervalSeq m (i + 1) ≤ intervalSeq m j :=
      (intervalSeq_strictMono m).monotone hij
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmono]
  obtain ⟨Q, hQ⟩ := htail
  have hR_lt : ∑ j ∈ Finset.range i, 2 ^ intervalSeq m j * (z j - 1) < 2 ^ a :=
    sum_intervalSeq_lt_pow fun j hj ↦ hz j (lt_trans hj hi)
  have hx_eq : x - 1 = (∑ j ∈ Finset.range i, 2 ^ intervalSeq m j * (z j - 1)) +
      2 ^ a * ((z i - 1) + B * Q) := by
    rw [hsum, hsplit, hQ]
    ring
  have hdiv : (x - 1) / 2 ^ a = (z i - 1) + B * Q := by
    rw [hx_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hR_lt, zero_add]
  have hzi_lt : z i - 1 < B := by
    have h1 := (hz i hi).1
    have h2 := (hz i hi).2
    change z i ≤ B at h2
    omega
  have hmod : ((x - 1) / 2 ^ intervalSeq m i) % 2 ^ 2 ^ maxStepExp m (intervalSeq m i) =
      z i - 1 := by
    change ((x - 1) / 2 ^ a) % B = z i - 1
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzi_lt]
  have hzi1 : 1 ≤ z i := (hz i hi).1
  rw [mixedRadixCoord_def, hmod, Nat.sub_add_cancel hzi1]

/-- Modular separation for distinct $x, y \in [1, 2^{a_w}]$: there is a least index $k < w$ at
which their mixed-radix coordinates differ, and for every sequence of functions $F_i$, the
weighted sums $x + \sum_{i < w} 2^{1 + a_{i + 1}} F_i(x_i)$ and
$y + \sum_{i < w} 2^{1 + a_{i + 1}} F_i(y_i)$ are distinct modulo $2^{a_{k + 1}}$ and hence
unequal. -/
theorem exists_lt_mixedRadixCoord_ne_and_sum_ne {m x y : ℕ}
    (hx : x ∈ Set.Icc 1 (2 ^ intervalSeq m (numIntervals m)))
    (hy : y ∈ Set.Icc 1 (2 ^ intervalSeq m (numIntervals m)))
    (hxy : x ≠ y) :
    ∃ k < numIntervals m,
      mixedRadixCoord m x k ≠ mixedRadixCoord m y k ∧
      (∀ i < k, mixedRadixCoord m x i = mixedRadixCoord m y i) ∧
      ∀ F : ℕ → ℕ → ℕ,
        x + ∑ i ∈ Finset.range (numIntervals m),
          2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m x i) ≠
        y + ∑ i ∈ Finset.range (numIntervals m),
          2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m y i) := by
  set w := numIntervals m
  have hex : ∃ k, k < w ∧ mixedRadixCoord m x k ≠ mixedRadixCoord m y k := by
    by_contra! hall
    have hx_sum := sub_one_eq_sum_mixedRadixCoord hx
    have hy_sum := sub_one_eq_sum_mixedRadixCoord hy
    have hsum_eq : ∑ i ∈ Finset.range w, 2 ^ intervalSeq m i * (mixedRadixCoord m x i - 1) =
        ∑ i ∈ Finset.range w, 2 ^ intervalSeq m i * (mixedRadixCoord m y i - 1) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hall i (Finset.mem_range.mp hi)]
    have hsub : x - 1 = y - 1 := hx_sum.trans (hsum_eq.trans hy_sum.symm)
    have hx1 := hx.1
    have hy1 := hy.1
    omega
  let k := Nat.find hex
  obtain ⟨hk_lt, hkne⟩ := Nat.find_spec hex
  have hk_min : ∀ i < k, mixedRadixCoord m x i = mixedRadixCoord m y i := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi ⟨lt_trans hi hk_lt, hne⟩
  refine ⟨k, hk_lt, hkne, hk_min, fun F heq ↦ ?_⟩
  have heq_sub : (x - 1) + ∑ i ∈ Finset.range w,
      2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m x i) =
      (y - 1) + ∑ i ∈ Finset.range w,
        2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m y i) := by
    have hx1 := hx.1
    have hy1 := hy.1
    omega
  rw [sub_one_eq_sum_mixedRadixCoord hx, sub_one_eq_sum_mixedRadixCoord hy] at heq_sub
  have hint : (∑ i ∈ Finset.range w,
        (2 : ℤ) ^ intervalSeq m i * ((mixedRadixCoord m x i : ℤ) - 1)) +
      (∑ i ∈ Finset.range w,
        (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) * (F i (mixedRadixCoord m x i) : ℤ)) =
      (∑ i ∈ Finset.range w,
        (2 : ℤ) ^ intervalSeq m i * ((mixedRadixCoord m y i : ℤ) - 1)) +
      (∑ i ∈ Finset.range w,
        (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) * (F i (mixedRadixCoord m y i) : ℤ)) := by
    have hcast : (((∑ i ∈ Finset.range w,
          2 ^ intervalSeq m i * (mixedRadixCoord m x i - 1)) +
        ∑ i ∈ Finset.range w,
          2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m x i) : ℕ) : ℤ) =
        (((∑ i ∈ Finset.range w,
          2 ^ intervalSeq m i * (mixedRadixCoord m y i - 1)) +
        ∑ i ∈ Finset.range w,
          2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m y i) : ℕ) : ℤ) :=
      congrArg Nat.cast heq_sub
    have hx_sub : ∀ i, ((mixedRadixCoord m x i - 1 : ℕ) : ℤ) = (mixedRadixCoord m x i : ℤ) - 1 :=
      fun i ↦ Int.ofNat_sub (mixedRadixCoord_mem_Icc m x i).1
    have hy_sub : ∀ i, ((mixedRadixCoord m y i - 1 : ℕ) : ℤ) = (mixedRadixCoord m y i : ℤ) - 1 :=
      fun i ↦ Int.ofNat_sub (mixedRadixCoord_mem_Icc m y i).1
    simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      hx_sub, hy_sub] using hcast
  have hdiff_zero :
      (∑ i ∈ Finset.range w, (2 : ℤ) ^ intervalSeq m i *
        ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ))) +
      (∑ i ∈ Finset.range w, (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) *
        ((F i (mixedRadixCoord m x i) : ℤ) - (F i (mixedRadixCoord m y i) : ℤ))) = 0 := by
    have h1 : ∑ i ∈ Finset.range w, (2 : ℤ) ^ intervalSeq m i *
        ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)) =
        (∑ i ∈ Finset.range w, (2 : ℤ) ^ intervalSeq m i * ((mixedRadixCoord m x i : ℤ) - 1)) -
        (∑ i ∈ Finset.range w, (2 : ℤ) ^ intervalSeq m i * ((mixedRadixCoord m y i : ℤ) - 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h2 : ∑ i ∈ Finset.range w, (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) *
        ((F i (mixedRadixCoord m x i) : ℤ) - (F i (mixedRadixCoord m y i) : ℤ)) =
        (∑ i ∈ Finset.range w,
          (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) * (F i (mixedRadixCoord m x i) : ℤ)) -
        (∑ i ∈ Finset.range w,
          (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) * (F i (mixedRadixCoord m y i) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  set M : ℤ := (2 : ℤ) ^ intervalSeq m (k + 1)
  have hdvd_second : M ∣ ∑ i ∈ Finset.range w, (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) *
      ((F i (mixedRadixCoord m x i) : ℤ) - (F i (mixedRadixCoord m y i) : ℤ)) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases lt_or_ge i k with hik | hki
    · rw [hk_min i hik, sub_self, mul_zero]
      exact dvd_zero M
    · have hle : intervalSeq m (k + 1) ≤ 1 + intervalSeq m (i + 1) := by
        have hmono := (intervalSeq_strictMono m).monotone (Nat.add_le_add_right hki 1)
        omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hle) _
  have hsplit_first : ∑ i ∈ Finset.range w, (2 : ℤ) ^ intervalSeq m i *
      ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)) =
      (2 : ℤ) ^ intervalSeq m k *
        ((mixedRadixCoord m x k : ℤ) - (mixedRadixCoord m y k : ℤ)) +
      ∑ i ∈ Finset.Ico (k + 1) w, (2 : ℤ) ^ intervalSeq m i *
        ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)) := by
    have h1 := (Finset.sum_range_add_sum_Ico
      (fun i ↦ (2 : ℤ) ^ intervalSeq m i *
        ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)))
      (Nat.le_of_lt hk_lt)).symm
    have hprefix : ∑ i ∈ Finset.range k, (2 : ℤ) ^ intervalSeq m i *
        ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hk_min i (Finset.mem_range.mp hi), sub_self, mul_zero]
    have h2 := Finset.sum_eq_sum_Ico_succ_bot hk_lt
      (fun i ↦ (2 : ℤ) ^ intervalSeq m i *
        ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)))
    linarith
  have hdvd_tail : M ∣ ∑ i ∈ Finset.Ico (k + 1) w, (2 : ℤ) ^ intervalSeq m i *
      ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hki : k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hmono := (intervalSeq_strictMono m).monotone hki
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hmono) _
  have hdvd_k : M ∣ (2 : ℤ) ^ intervalSeq m k *
      ((mixedRadixCoord m x k : ℤ) - (mixedRadixCoord m y k : ℤ)) := by
    have hsum_dvd : M ∣ ((2 : ℤ) ^ intervalSeq m k *
          ((mixedRadixCoord m x k : ℤ) - (mixedRadixCoord m y k : ℤ)) +
        ∑ i ∈ Finset.Ico (k + 1) w, (2 : ℤ) ^ intervalSeq m i *
          ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ))) +
        ∑ i ∈ Finset.range w, (2 : ℤ) ^ (1 + intervalSeq m (i + 1)) *
          ((F i (mixedRadixCoord m x i) : ℤ) - (F i (mixedRadixCoord m y i) : ℤ)) := by
      rw [← hsplit_first, hdiff_zero]
      exact dvd_zero M
    have h3 : M ∣ (2 : ℤ) ^ intervalSeq m k *
          ((mixedRadixCoord m x k : ℤ) - (mixedRadixCoord m y k : ℤ)) +
        ∑ i ∈ Finset.Ico (k + 1) w, (2 : ℤ) ^ intervalSeq m i *
          ((mixedRadixCoord m x i : ℤ) - (mixedRadixCoord m y i : ℤ)) :=
      (dvd_add_left hdvd_second).mp hsum_dvd
    exact (dvd_add_left hdvd_tail).mp h3
  have hdvd_diff : (2 : ℤ) ^ 2 ^ maxStepExp m (intervalSeq m k) ∣
      ((mixedRadixCoord m x k : ℤ) - (mixedRadixCoord m y k : ℤ)) := by
    have hM : M = (2 : ℤ) ^ intervalSeq m k * (2 : ℤ) ^ 2 ^ maxStepExp m (intervalSeq m k) := by
      change (2 : ℤ) ^ intervalSeq m (k + 1) = _
      rw [intervalSeq_succ, pow_add]
    rw [hM] at hdvd_k
    exact (mul_dvd_mul_iff_left (by positivity)).mp hdvd_k
  have habs_lt : |(mixedRadixCoord m x k : ℤ) - (mixedRadixCoord m y k : ℤ)| <
      (2 : ℤ) ^ 2 ^ maxStepExp m (intervalSeq m k) := by
    have hxk := mixedRadixCoord_mem_Icc m x k
    have hyk := mixedRadixCoord_mem_Icc m y k
    have hxk1 : (1 : ℤ) ≤ (mixedRadixCoord m x k : ℤ) := by exact_mod_cast hxk.1
    have hxk2 : (mixedRadixCoord m x k : ℤ) ≤ (2 : ℤ) ^ 2 ^ maxStepExp m (intervalSeq m k) := by
      exact_mod_cast hxk.2
    have hyk1 : (1 : ℤ) ≤ (mixedRadixCoord m y k : ℤ) := by exact_mod_cast hyk.1
    have hyk2 : (mixedRadixCoord m y k : ℤ) ≤ (2 : ℤ) ^ 2 ^ maxStepExp m (intervalSeq m k) := by
      exact_mod_cast hyk.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hzero_diff : (mixedRadixCoord m x k : ℤ) - (mixedRadixCoord m y k : ℤ) = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdvd_diff habs_lt
  have hkeq : mixedRadixCoord m x k = mixedRadixCoord m y k := by
    exact_mod_cast sub_eq_zero.mp hzero_diff
  exact hkne hkeq

/-- Direct injectivity form of modular separation for any sequence of functions $F_i$ on
$[1, 2^{a_w}]$. -/
lemma weighted_sum_mixedRadixCoord_ne {m x y : ℕ}
    (hx : x ∈ Set.Icc 1 (2 ^ intervalSeq m (numIntervals m)))
    (hy : y ∈ Set.Icc 1 (2 ^ intervalSeq m (numIntervals m)))
    (hxy : x ≠ y) (F : ℕ → ℕ → ℕ) :
    x + ∑ i ∈ Finset.range (numIntervals m),
      2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m x i) ≠
    y + ∑ i ∈ Finset.range (numIntervals m),
      2 ^ (1 + intervalSeq m (i + 1)) * F i (mixedRadixCoord m y i) := by
  obtain ⟨_, _, _, _, hne⟩ := exists_lt_mixedRadixCoord_ne_and_sum_ne hx hy hxy
  exact hne F

/-! ### Continuous relaxation and interval-count upper bound -/

/-- The relaxed step size $2^{\ell'} = (m - b) / (2 \log_2 m)$ solving
$b + (2 \log_2 m) 2^{\ell'} = m$. -/
noncomputable def relaxedStepPow (m : ℕ) (b : ℝ) : ℝ :=
  ((m : ℝ) - b) / (2 * Real.logb 2 (m : ℝ))

lemma relaxedStepPow_def (m : ℕ) (b : ℝ) :
    relaxedStepPow m b = ((m : ℝ) - b) / (2 * Real.logb 2 (m : ℝ)) := by
  rfl

/-- The real exponent $\ell' = \log_2(\mathrm{relaxedStepPow}(m, b))$ of the relaxed recurrence. -/
noncomputable def relaxedStepExp (m : ℕ) (b : ℝ) : ℝ :=
  Real.logb 2 (relaxedStepPow m b)

lemma relaxedStepExp_def (m : ℕ) (b : ℝ) :
    relaxedStepExp m b = Real.logb 2 (relaxedStepPow m b) := by
  rfl

/-- Whenever `relaxedStepPow m b > 0`, the real exponent $\ell' = \mathrm{relaxedStepExp}(m, b)$
satisfies $b + (2 \log_2 m) 2^{\ell'} = m$. -/
lemma add_two_mul_logb_rpow_relaxedStepExp {m : ℕ} {b : ℝ} (hb : 0 < relaxedStepPow m b) :
    b + 2 * Real.logb 2 (m : ℝ) * (2 : ℝ) ^ relaxedStepExp m b = (m : ℝ) := by
  have hlog : Real.logb 2 (m : ℝ) ≠ 0 := by
    intro h0
    rw [relaxedStepPow_def, h0, mul_zero, div_zero] at hb
    exact lt_irrefl 0 hb
  rw [relaxedStepExp_def, Real.rpow_logb two_pos (by norm_num) hb, relaxedStepPow_def]
  field_simp
  ring

/-- Relaxed real endpoint sequence $b_0, b_1, \dots$ starting at $b_0 = 0$ with recurrence
$b_{i + 1} = b_i + \mathrm{relaxedStepPow}(m, b_i)$. -/
noncomputable def relaxedSeq (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => relaxedSeq m i + relaxedStepPow m (relaxedSeq m i)

@[simp, grind =]
lemma relaxedSeq_zero (m : ℕ) : relaxedSeq m 0 = 0 := by
  rfl

@[simp, grind =]
lemma relaxedSeq_succ (m i : ℕ) :
    relaxedSeq m (i + 1) = relaxedSeq m i + relaxedStepPow m (relaxedSeq m i) := by
  rfl

/-- Closed form of the relaxed sequence:
$b_k = m (1 - ((2 \log_2 m - 1) / (2 \log_2 m))^k)$ whenever $1 < 2 \log_2 m$. -/
lemma relaxedSeq_eq_closed_form {m : ℕ} (hm : 1 < 2 * Real.logb 2 (m : ℝ)) (k : ℕ) :
    relaxedSeq m k =
      (m : ℝ) * (1 - ((2 * Real.logb 2 (m : ℝ) - 1) / (2 * Real.logb 2 (m : ℝ))) ^ k) := by
  have hlog : Real.logb 2 (m : ℝ) ≠ 0 := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [relaxedSeq_succ, relaxedStepPow_def, ih, pow_succ]
    field_simp
    ring

/-- When $\log_2 m > 17$, the relaxed sequence `relaxedSeq m` eventually exceeds $m - 8$. -/
lemma exists_gt_sub_eight_relaxedSeq {m : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    ∃ w', (m : ℝ) - 8 < relaxedSeq m w' := by
  have hm8 : 8 ≤ m := eight_le_of_seventeen_lt_logb hm17
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set q := 2 * Real.logb 2 (m : ℝ)
  have hq : 1 < q := by linarith
  set μ := (q - 1) / q
  have hμ_lt : μ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨w', hw'⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 8) hm_pos) hμ_lt
  refine ⟨w', ?_⟩
  rw [relaxedSeq_eq_closed_form hq w']
  have hmul : (m : ℝ) * μ ^ w' < 8 := by
    have h := mul_lt_mul_of_pos_left hw' hm_pos
    rwa [mul_div_cancel₀ 8 hm_pos.ne'] at h
  linarith

/-- Number of relaxed intervals $w'$: the smallest index at which `relaxedSeq m w'` exceeds $m - 8$
(and $0$ when $\log_2 m \le 17$). -/
noncomputable def relaxedNumIntervals (m : ℕ) : ℕ := by
  classical
  exact if hm17 : 17 < Real.logb 2 (m : ℝ) then
    Nat.find (exists_gt_sub_eight_relaxedSeq hm17)
  else 0

/-- When $\log_2 m \le 17$, `relaxedNumIntervals m` defaults to $0$. -/
lemma relaxedNumIntervals_eq_zero_of_le {m : ℕ} (hm : Real.logb 2 (m : ℝ) ≤ 17) :
    relaxedNumIntervals m = 0 := by
  unfold relaxedNumIntervals
  split_ifs with h
  · linarith
  · rfl

/-- When $\log_2 m > 17$, the relaxed stopping index `relaxedNumIntervals m` satisfies
$m - 8 < \mathrm{relaxedSeq}(m, \mathrm{relaxedNumIntervals}(m))$. -/
lemma sub_eight_lt_relaxedSeq_relaxedNumIntervals {m : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    (m : ℝ) - 8 < relaxedSeq m (relaxedNumIntervals m) := by
  unfold relaxedNumIntervals
  split_ifs with h
  · exact Nat.find_spec (exists_gt_sub_eight_relaxedSeq h)
  · exact absurd hm17 h

/-- Every index $i < \mathrm{relaxedNumIntervals}(m)$ satisfies
$\mathrm{relaxedSeq}(m, i) \le m - 8$. -/
lemma relaxedSeq_le_sub_eight_of_lt {m i : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ))
    (hi : i < relaxedNumIntervals m) :
    relaxedSeq m i ≤ (m : ℝ) - 8 := by
  unfold relaxedNumIntervals at hi
  split_ifs at hi with h
  · exact le_of_not_gt (Nat.find_min (exists_gt_sub_eight_relaxedSeq h) hi)
  · exact absurd hm17 h

/-- When $\log_2 m > 17$, at least one relaxed interval is used
($1 \le \mathrm{relaxedNumIntervals}(m)$). -/
lemma one_le_relaxedNumIntervals {m : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    1 ≤ relaxedNumIntervals m := by
  have hm9 : 9 ≤ m := nine_le_of_seventeen_lt_logb hm17
  have hm_cast : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm9
  have hlt := sub_eight_lt_relaxedSeq_relaxedNumIntervals hm17
  by_contra! h0
  have heq : relaxedNumIntervals m = 0 := by omega
  rw [heq, relaxedSeq_zero] at hlt
  linarith

/-- Pointwise dominance of the greedy endpoints over the relaxed endpoints:
for $\log_2 m > 17$ and $k \le \mathrm{numIntervals}(m)$, $b_k \le a_k$. -/
lemma relaxedSeq_le_intervalSeq {m k : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ))
    (hk : k ≤ numIntervals m) :
    relaxedSeq m k ≤ (intervalSeq m k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < numIntervals m := Nat.lt_of_succ_le hk
    have ihk : relaxedSeq m k ≤ (intervalSeq m k : ℝ) := ih (Nat.le_of_lt hk_lt)
    set ak := intervalSeq m k
    set ℓk := maxStepExp m ak
    set bk := relaxedSeq m k
    set pk := relaxedStepPow m bk
    rw [relaxedSeq_succ, intervalSeq_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hpow : pk ≤ (2 : ℝ) ^ ℓk
    · linarith
    · push Not at hpow
      have hgt_nat := maxStepExp_gt_m m ak
      have hgt_real : (m : ℝ) < (ak : ℝ) + (2 * (ℓk : ℝ) + 8) * (2 : ℝ) ^ ℓk := by
        have hrew : (ak + (ℓk + 4) * 2 ^ (ℓk + 1) : ℕ) = ak + (2 * ℓk + 8) * 2 ^ ℓk := by
          rw [pow_succ]
          ring
        rw [hrew] at hgt_nat
        exact_mod_cast hgt_nat
      have hak_next :
          (m : ℝ) - (2 * (ℓk : ℝ) + 7) * (2 : ℝ) ^ ℓk < (ak : ℝ) + (2 : ℝ) ^ ℓk := by
        linarith
      have hbk_next : bk + pk = (m : ℝ) - (2 * Real.logb 2 (m : ℝ) - 1) * pk := by
        have hlog : Real.logb 2 (m : ℝ) ≠ 0 := by linarith
        have hpk_def : pk = ((m : ℝ) - bk) / (2 * Real.logb 2 (m : ℝ)) :=
          relaxedStepPow_def m bk
        rw [hpk_def]
        field_simp
        ring
      have hℓ_le : (ℓk : ℝ) ≤ Real.logb 2 (m : ℝ) - 4 := maxStepExp_le_logb_sub_four hm17
      have hpk_pos : 0 < pk := lt_trans (by positivity) hpow
      have hmul1 : (2 * (ℓk : ℝ) + 7) * (2 : ℝ) ^ ℓk < (2 * (ℓk : ℝ) + 7) * pk :=
        mul_lt_mul_of_pos_left hpow (by positivity)
      have hmul2 : (2 * (ℓk : ℝ) + 7) * pk ≤ (2 * Real.logb 2 (m : ℝ) - 1) * pk :=
        mul_le_mul_of_nonneg_right (by linarith) hpk_pos.le
      linarith

/-- When $\log_2 m > 17$, the greedy interval count is bounded above by the relaxed interval count:
$\mathrm{numIntervals}(m) \le \mathrm{relaxedNumIntervals}(m)$. -/
theorem numIntervals_le_relaxedNumIntervals {m : ℕ} (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    numIntervals m ≤ relaxedNumIntervals m := by
  have hm8 : 8 ≤ m := eight_le_of_seventeen_lt_logb hm17
  by_contra! hlt
  have hle_seq : relaxedSeq m (relaxedNumIntervals m) ≤
      (intervalSeq m (relaxedNumIntervals m) : ℝ) :=
    relaxedSeq_le_intervalSeq hm17 (Nat.le_of_lt hlt)
  have hle_m8 : intervalSeq m (relaxedNumIntervals m) ≤ m - 8 :=
    intervalSeq_le_sub_eight_of_lt hm8 hlt
  have hcast : (intervalSeq m (relaxedNumIntervals m) : ℝ) ≤ (m : ℝ) - 8 := by
    have hsub : ((m - 8 : ℕ) : ℝ) = (m : ℝ) - 8 := by
      rw [Nat.cast_sub hm8, Nat.cast_ofNat]
    rw [← hsub]
    exact_mod_cast hle_m8
  have hgt := sub_eight_lt_relaxedSeq_relaxedNumIntervals hm17
  linarith

/-- When $\log_2 m > 17$, the relaxed stopping index satisfies
$\mathrm{relaxedNumIntervals}(m) \le 2 \ln(2) \log_2^2(m) - 1$. -/
theorem relaxedNumIntervals_le_two_log_two_mul_logb_sq_sub_one {m : ℕ}
    (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    (relaxedNumIntervals m : ℝ) ≤ 2 * Real.log 2 * (Real.logb 2 (m : ℝ)) ^ 2 - 1 := by
  have hm8 : 8 ≤ m := eight_le_of_seventeen_lt_logb hm17
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set w' := relaxedNumIntervals m
  have hw'1 : 1 ≤ w' := one_le_relaxedNumIntervals hm17
  set q := 2 * Real.logb 2 (m : ℝ)
  have hq : 34 < q := by linarith
  set μ := (q - 1) / q
  have hμ_pos : 0 < μ := div_pos (by linarith) (by linarith)
  have hbw' : relaxedSeq m (w' - 1) ≤ (m : ℝ) - 8 :=
    relaxedSeq_le_sub_eight_of_lt hm17 (by omega)
  rw [relaxedSeq_eq_closed_form (by linarith) (w' - 1)] at hbw'
  have h8_le : 8 ≤ (m : ℝ) * μ ^ (w' - 1) := by linarith
  have hinv_pow : (1 / μ) ^ (w' - 1) ≤ (m : ℝ) / 8 := by
    rw [one_div, inv_pow]
    have hpow_pos : 0 < μ ^ (w' - 1) := pow_pos hμ_pos _
    rw [inv_le_iff_one_le_mul₀ hpow_pos]
    have hdiv : 1 ≤ (m : ℝ) / 8 * μ ^ (w' - 1) := by linarith
    exact hdiv
  have hlog_le : ((w' - 1 : ℕ) : ℝ) * Real.log (1 / μ) ≤ Real.log ((m : ℝ) / 8) := by
    have hlog := Real.log_le_log (pow_pos (div_pos one_pos hμ_pos) _) hinv_pow
    rwa [Real.log_pow] at hlog
  have hlog_mu_ge : 1 / q ≤ Real.log (1 / μ) := by
    have hpos_inv : 0 < 1 / μ := div_pos one_pos hμ_pos
    have hbound := Real.one_sub_inv_le_log_of_pos hpos_inv
    have hsimp : 1 - (1 / μ)⁻¹ = 1 / q := by
      have hlog : Real.logb 2 (m : ℝ) ≠ 0 := by linarith
      rw [one_div, inv_inv]
      change 1 - (2 * Real.logb 2 (m : ℝ) - 1) / (2 * Real.logb 2 (m : ℝ)) =
        1 / (2 * Real.logb 2 (m : ℝ))
      field_simp
      ring
    rwa [hsimp] at hbound
  have hw'_sub : ((w' - 1 : ℕ) : ℝ) ≤ q * Real.log ((m : ℝ) / 8) := by
    have hlog_mu_pos : 0 < Real.log (1 / μ) := lt_of_lt_of_le (by positivity) hlog_mu_ge
    have h1 : ((w' - 1 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) / 8) / Real.log (1 / μ) :=
      (le_div_iff₀ hlog_mu_pos).mpr hlog_le
    have hlog_m8_nonneg : 0 ≤ Real.log ((m : ℝ) / 8) := by
      apply Real.log_nonneg
      have hm_cast : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      linarith
    have h2 : Real.log ((m : ℝ) / 8) / Real.log (1 / μ) ≤
        Real.log ((m : ℝ) / 8) / (1 / q) :=
      div_le_div_of_nonneg_left hlog_m8_nonneg (by positivity) hlog_mu_ge
    have h3 : Real.log ((m : ℝ) / 8) / (1 / q) = q * Real.log ((m : ℝ) / 8) := by
      field_simp
    linarith
  have hlog_m8 : Real.log ((m : ℝ) / 8) = Real.log 2 * (Real.logb 2 (m : ℝ) - 3) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [Real.log_div hm_pos.ne' (by norm_num), h8, Real.log_pow, ← Real.log_div_log]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
    ring
  have hlog2_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hsix : 2 ≤ 6 * Real.log 2 * Real.logb 2 (m : ℝ) := by
    have h1 : 6 * ((1 : ℝ) / 2) * 17 ≤ 6 * Real.log 2 * Real.logb 2 (m : ℝ) := by
      have hmul : (1 : ℝ) / 2 * 17 ≤ Real.log 2 * Real.logb 2 (m : ℝ) :=
        mul_le_mul hlog2_half hm17.le (by positivity) (by positivity)
      linarith
    linarith
  have hw'_cast : ((w' - 1 : ℕ) : ℝ) = (w' : ℝ) - 1 := by
    rw [Nat.cast_sub hw'1, Nat.cast_one]
  rw [hw'_cast, hlog_m8] at hw'_sub
  have hexpand : q * (Real.log 2 * (Real.logb 2 (m : ℝ) - 3)) =
      2 * Real.log 2 * (Real.logb 2 (m : ℝ)) ^ 2 - 6 * Real.log 2 * Real.logb 2 (m : ℝ) := by
    change (2 * Real.logb 2 (m : ℝ)) * (Real.log 2 * (Real.logb 2 (m : ℝ) - 3)) = _
    ring
  linarith

/-- When $\log_2 m > 17$, the number of greedy intervals satisfies
$\mathrm{numIntervals}(m) \le 2 \ln(2) \log_2^2(m) - 1$. -/
theorem numIntervals_le_two_log_two_mul_logb_sq_sub_one {m : ℕ}
    (hm17 : 17 < Real.logb 2 (m : ℝ)) :
    (numIntervals m : ℝ) ≤ 2 * Real.log 2 * (Real.logb 2 (m : ℝ)) ^ 2 - 1 := by
  have hle : (numIntervals m : ℝ) ≤ (relaxedNumIntervals m : ℝ) := by
    exact_mod_cast numIntervals_le_relaxedNumIntervals hm17
  exact hle.trans (relaxedNumIntervals_le_two_log_two_mul_logb_sq_sub_one hm17)

/-! ### Asymptotic bounds for large $n$ -/

private lemma isLittleO_four_log_two_logb_cube {s : ℝ} (hs : 0 < s) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ ↦ 4 * Real.log 2 * (Real.logb 2 x) ^ 3)
      (fun x : ℝ ↦ x ^ s) := by
  have hlog : Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ ↦ (Real.log x) ^ (3 : ℝ)) (fun x : ℝ ↦ x ^ s) :=
    isLittleO_log_rpow_rpow_atTop 3 hs
  have hpow : (fun x : ℝ ↦ (Real.log x) ^ 3) =ᶠ[Filter.atTop]
      (fun x : ℝ ↦ (Real.log x) ^ (3 : ℝ)) :=
    Filter.Eventually.of_forall fun x ↦ (Real.rpow_natCast (Real.log x) 3).symm
  have hlog3 : Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ ↦ (Real.log x) ^ 3) (fun x : ℝ ↦ x ^ s) :=
    hpow.trans_isLittleO hlog
  have hconst : Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ ↦ (4 / (Real.log 2) ^ 2) * (Real.log x) ^ 3) (fun x : ℝ ↦ x ^ s) :=
    hlog3.const_mul_left (4 / (Real.log 2) ^ 2)
  have heq : (fun x : ℝ ↦ 4 * Real.log 2 * (Real.logb 2 x) ^ 3) =ᶠ[Filter.atTop]
      (fun x : ℝ ↦ (4 / (Real.log 2) ^ 2) * (Real.log x) ^ 3) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [← Real.log_div_log]
    field_simp
  exact heq.trans_isLittleO hconst

/-- For sufficiently large $n$, the polylogarithmic loss $4 \ln(2) \log_2^3(n)$ is smaller than
$6 n^{5/6}$. -/
theorem eventually_four_log_two_logb_cube_le_six_rpow :
    ∀ᶠ n : ℕ in Filter.atTop,
      4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3 ≤ 6 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  have ho := (isLittleO_four_log_two_logb_cube (by norm_num : (0 : ℝ) < 5 / 6)).bound
    (by norm_num : (0 : ℝ) < 6)
  have hnat := tendsto_natCast_atTop_atTop.eventually ho
  filter_upwards [hnat, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hn_one
  have hlog2_nonneg : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hlhs_nonneg : 0 ≤ 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3 := by positivity
  have hrhs_nonneg : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := by positivity
  simpa only [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg] using hn

/-- For sufficiently large $n$, the floor term satisfies
$\lfloor 4 \ln(2) \log_2^3(n) \rfloor + 8 \le n$, the core size $m = \mathrm{coreCliqueSize}(n)$
satisfies $\log_2 m > 17$, and the total vertex count of the clique-sum graph satisfies
$m + 2 \sum_{i < w} \ell_i \le n$. -/
theorem eventually_vertexCount_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ⌊4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3⌋₊ + 8 ≤ n ∧
      17 < Real.logb 2 (coreCliqueSize n : ℝ) ∧
      coreCliqueSize n + 2 * ∑ i ∈ Finset.range (numIntervals (coreCliqueSize n)),
        maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i) ≤ n := by
  have ho := (isLittleO_four_log_two_logb_cube one_pos).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hnat := tendsto_natCast_atTop_atTop.eventually ho
  filter_upwards [hnat, Filter.eventually_ge_atTop (2 ^ 19)] with n hn hn_big
  set fn : ℝ := 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3
  have hn_real : (524288 : ℝ) ≤ (n : ℝ) := by
    have hpow : 524288 ≤ n := by omega
    exact_mod_cast hpow
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_n_ge : (19 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    calc (2 : ℝ) ^ (19 : ℝ) = 524288 := by norm_num
      _ ≤ (n : ℝ) := hn_real
  have hfn_nonneg : 0 ≤ fn := by
    have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
    positivity
  have hfn_half : fn ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    have hrpow1 : (n : ℝ) ^ (1 : ℝ) = (n : ℝ) := Real.rpow_one (n : ℝ)
    have hn_nonneg : 0 ≤ (n : ℝ) ^ (1 : ℝ) := by positivity
    have h : ‖fn‖ ≤ 1 / 2 * ‖(n : ℝ) ^ (1 : ℝ)‖ := hn
    rwa [Real.norm_of_nonneg hfn_nonneg, Real.norm_of_nonneg hn_nonneg, hrpow1] at h
  have hfn_ge_eight : 8 ≤ fn := by
    have hlog2_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hcube : (19 : ℝ) ^ 3 ≤ (Real.logb 2 (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hlogb_n_ge 3
    have hmul : (1 : ℝ) / 2 * (19 : ℝ) ^ 3 ≤ Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3 :=
      mul_le_mul hlog2_half hcube (by norm_num) hlog2_pos.le
    change 8 ≤ 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3
    linarith
  have hfloor_le_fn : (⌊fn⌋₊ : ℝ) ≤ fn := Nat.floor_le hfn_nonneg
  have hfloor_add_eight : ⌊fn⌋₊ + 8 ≤ n := by
    have hreal : ((⌊fn⌋₊ + 8 : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    exact_mod_cast hreal
  have hfloor_ge_eight : 8 ≤ ⌊fn⌋₊ := Nat.le_floor hfn_ge_eight
  set m := coreCliqueSize n
  have hm_le_n : m ≤ n := by
    rw [show m = n - ⌊fn⌋₊ + 8 from coreCliqueSize_def n]
    omega
  have hm_real_eq : (m : ℝ) = (n : ℝ) - (⌊fn⌋₊ : ℝ) + 8 := by
    rw [show m = n - ⌊fn⌋₊ + 8 from coreCliqueSize_def n,
      Nat.cast_add, Nat.cast_sub (by omega : ⌊fn⌋₊ ≤ n), Nat.cast_ofNat]
  have hm_gt_pow17 : (2 : ℝ) ^ (17 : ℝ) < (m : ℝ) := by
    calc (2 : ℝ) ^ (17 : ℝ) = 131072 := by norm_num
      _ < (m : ℝ) := by linarith
  have hm17 : 17 < Real.logb 2 (m : ℝ) :=
    (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hm_gt_pow17
  refine ⟨hfloor_add_eight, hm17, ?_⟩
  have hm8 : 8 ≤ m := eight_le_coreCliqueSize n
  have hsum_le : ((∑ i ∈ Finset.range (numIntervals m),
      maxStepExp m (intervalSeq m i) : ℕ) : ℝ) ≤
      (numIntervals m : ℝ) * Real.logb 2 (m : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ i ∈ Finset.range (numIntervals m), (maxStepExp m (intervalSeq m i) : ℝ)
        ≤ ∑ _i ∈ Finset.range (numIntervals m), Real.logb 2 (m : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ maxStepExp_le_logb hm8
      _ = (numIntervals m : ℝ) * Real.logb 2 (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hw_le := numIntervals_le_two_log_two_mul_logb_sq_sub_one hm17
  have h2w_logb : 2 * ((numIntervals m : ℝ) * Real.logb 2 (m : ℝ)) ≤
      4 * Real.log 2 * (Real.logb 2 (m : ℝ)) ^ 3 - 2 * Real.logb 2 (m : ℝ) := by
    have hmul : (numIntervals m : ℝ) * Real.logb 2 (m : ℝ) ≤
        (2 * Real.log 2 * (Real.logb 2 (m : ℝ)) ^ 2 - 1) * Real.logb 2 (m : ℝ) :=
      mul_le_mul_of_nonneg_right hw_le (by linarith)
    linarith
  have hlogb_m_le_n : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
    exact Real.logb_le_logb_of_le one_lt_two hm_pos hm_le_real
  have hcube_le : 4 * Real.log 2 * (Real.logb 2 (m : ℝ)) ^ 3 ≤ fn := by
    have hpow3 : (Real.logb 2 (m : ℝ)) ^ 3 ≤ (Real.logb 2 (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hlogb_m_le_n 3
    change 4 * Real.log 2 * (Real.logb 2 (m : ℝ)) ^ 3 ≤
      4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3
    exact mul_le_mul_of_nonneg_left hpow3 (by positivity)
  have hfn_lt_floor : fn - 1 < (⌊fn⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one fn
    linarith
  have hm_upper : (m : ℝ) ≤ (n : ℝ) - fn + 9 := by linarith
  have htotal_real : ((m + 2 * ∑ i ∈ Finset.range (numIntervals m),
      maxStepExp m (intervalSeq m i) : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact_mod_cast htotal_real

/-- For sufficiently large $n$,
$2^{n - 4 \ln(2) \log_2^3(n)} \le 2^{\mathrm{coreCliqueSize}(n) - 8}$. -/
theorem eventually_two_rpow_le_two_pow_coreCliqueSize :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((n : ℝ) - 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3) ≤
        ((2 ^ (coreCliqueSize n - 8) : ℕ) : ℝ) := by
  filter_upwards [eventually_vertexCount_le, Filter.eventually_ge_atTop 1] with n hn hn1
  set fn : ℝ := 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3
  have hfloor_add_eight : ⌊fn⌋₊ + 8 ≤ n := hn.1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hfn_nonneg : 0 ≤ fn := by
    have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hn_one
    have hlog2_nonneg : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    positivity
  have hcore_sub : coreCliqueSize n - 8 = n - ⌊fn⌋₊ := by
    have hc : coreCliqueSize n = n - ⌊fn⌋₊ + 8 := coreCliqueSize_def n
    rw [hc, Nat.add_sub_cancel]
  rw [hcore_sub, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [Nat.cast_sub (by omega : ⌊fn⌋₊ ≤ n)]
  have hfloor_le : (⌊fn⌋₊ : ℝ) ≤ fn := Nat.floor_le hfn_nonneg
  linarith

end Papers.arxiv_2609_21739
