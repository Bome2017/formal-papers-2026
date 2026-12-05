module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Pach, "How large part of a graph can
   be covered by the neighborhoods of k vertices?", arXiv:2604.27639,
   https://arxiv.org/abs/2604.27639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Estimates and Descartes Sign-Variation Bounds for Neighborhood Coverage

This module formalizes the analytic, convexity, and polynomial inequalities from Section 2 of
János Pach, *"How large part of a graph can be covered by the neighborhoods of $k$ vertices?"*
(`arXiv:2604.27639`, dated `2026-04-30`):

1. **Concave coverage profile (`pachConcaveFn`)**:
   $f(x) = 1 - (1 - x)^{k - 1}$ is concave on $[0, 1]$, nonnegative on $[0, 1]$, and satisfies the
   chord-ratio monotonicity inequality $f(x)/x \ge f(s)/s$ for $0 < x \le s \le 1$ (cleared of
   division at $x = 0$ as $(f(s)/s) x \le f(x)$).
2. **Descartes polynomial analysis (`pachPPoly`, `pachQPoly`)**:
   In the range $c \le s \le \sqrt{c}$ ($x = 1 - s$), both polynomials
   $P(x) = \sum_{i=0}^{k-1} (1 - c)^{k - 1 - i} x^i - \sum_{i=0}^{k-2} x^i$ and
   $Q(x) = \sqrt{c} \sum_{i=0}^{k-2} x^i - x^{k-1}$ have exact sign variation count $1$, so
   Descartes' rule of signs (`Polynomial.roots_countP_pos_le_signVariations`) forces at most one
   positive root, establishing nonnegativity of $P$ on $[1 - \sqrt{c}, \infty)$ (when
   $G(c) \le \sqrt{c}$) and of $Q$ on $[0, 1 - c]$ (when $G(c) \ge \sqrt{c}$).
3. **Key analytic inequality**:
   For $k \ge 2$, $0 < c < 1$, and $s \in [c, \sqrt{c}]$,
   $F(s) = s + \frac{1 - (1 - s)^{k - 1}}{s}(c - s^2) \ge \min\{1 - (1 - c)^k, \sqrt{c}\}$.

## Main declarations

- `Papers.arxiv_2604_27639.pachConcaveFn`,
  `Papers.arxiv_2604_27639.pachConcaveFn_concaveOn`,
  `Papers.arxiv_2604_27639.pachConcaveFn_div_ge_div`,
  `Papers.arxiv_2604_27639.mul_pachConcaveFn_le`:
  concavity and chord-slope bound for $f(x) = 1 - (1 - x)^{k - 1}$.
- `Papers.arxiv_2604_27639.pachF`, `Papers.arxiv_2604_27639.pachG`,
  `Papers.arxiv_2604_27639.pachPPoly`, `Papers.arxiv_2604_27639.pachQPoly`:
  auxiliary rational expression $F(s)$, target $G(c)$, and Case 1 / Case 2 polynomials.
- `Papers.arxiv_2604_27639.pachPPoly_signVariations_eq_one`,
  `Papers.arxiv_2604_27639.pachPPoly_eval_one_sub_sqrt`,
  `Papers.arxiv_2604_27639.pachPPoly_nonneg_of_ge_one_sub_sqrt`,
  `Papers.arxiv_2604_27639.pachQPoly_signVariations_eq_one`,
  `Papers.arxiv_2604_27639.pachQPoly_eval_one_sub_nonneg_iff`,
  `Papers.arxiv_2604_27639.pachQPoly_nonneg_on_Icc`:
  Descartes sign-variation analysis and endpoint nonnegativity.
- `Papers.arxiv_2604_27639.pachF_ge_min_pachG_sqrt`,
  `Papers.arxiv_2604_27639.pachF_ge_min_pachG_sqrt_of_nonneg`:
  main analytic lower bound.

## Source correspondence

Corresponds to `GriffithsProblem.tex` (`arXiv:2604.27639`):
- Eq. (3) (lines 164–175): `pachConcaveFn`, `pachConcaveFn_concaveOn`,
  `pachConcaveFn_div_ge_div`, `mul_pachConcaveFn_le`.
- Lemma 2 and Eq. (4) (lines 199–348): `pachF`, `pachG`, `pachPPoly`, `pachQPoly`,
  `pachF_sub_pachG_eq_mul_pachPPoly`, `pachF_sub_sqrt_eq_mul_pachQPoly`,
  `pachPPoly_signVariations_eq_one`, `pachQPoly_signVariations_eq_one`,
  `pachF_ge_min_pachG_sqrt`.
-/

public section

namespace Papers.arxiv_2604_27639

open Polynomial

/-! ### 1. Concave coverage function and chord-ratio bound -/

section ConcaveFn

/-- The function $f(x) = 1 - (1 - x)^{k - 1}$ measuring the coverage probability of a vertex of
fractional degree $x = d(u)/n$ under $k - 1$ uniformly random vertices. -/
noncomputable def pachConcaveFn (k : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) ^ (k - 1)

/-- Definitional expansion of `pachConcaveFn`. -/
theorem pachConcaveFn_def (k : ℕ) (x : ℝ) :
    pachConcaveFn k x = 1 - (1 - x) ^ (k - 1) := by
  rfl

@[simp, grind =]
theorem pachConcaveFn_zero (k : ℕ) : pachConcaveFn k 0 = 0 := by
  simp [pachConcaveFn_def]

@[simp, grind =]
theorem pachConcaveFn_one {k : ℕ} (hk : 2 ≤ k) : pachConcaveFn k 1 = 1 := by
  have hk1 : k - 1 ≠ 0 := by omega
  simp [pachConcaveFn_def, hk1]

/-- On `[0, 1]`, `pachConcaveFn k x` is nonnegative. -/
theorem pachConcaveFn_nonneg (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ pachConcaveFn k x := by
  rw [pachConcaveFn_def, sub_nonneg]
  exact pow_le_one₀ (sub_nonneg.mpr hx1) (by linarith)

/-- `pachConcaveFn k` is concave on `[0, 1]` for every `k : ℕ`. -/
theorem pachConcaveFn_concaveOn (k : ℕ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (pachConcaveFn k) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpow := (convexOn_pow (k - 1) (𝕜 := ℝ)).2
    (show (0 : ℝ) ≤ 1 - x by linarith [hx.2])
    (show (0 : ℝ) ≤ 1 - y by linarith [hy.2]) ha hb hab
  have hlin : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]
    calc a * (1 - x) + b * (1 - y)
        = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  rw [hlin] at hpow
  simp only [smul_eq_mul, pachConcaveFn_def] at hpow ⊢
  calc a * (1 - (1 - x) ^ (k - 1)) + b * (1 - (1 - y) ^ (k - 1))
      = (a + b) - (a * (1 - x) ^ (k - 1) + b * (1 - y) ^ (k - 1)) := by ring
    _ = 1 - (a * (1 - x) ^ (k - 1) + b * (1 - y) ^ (k - 1)) := by rw [hab]
    _ ≤ 1 - (1 - (a * x + b * y)) ^ (k - 1) := by linarith

/-- Geometric-sum factorization $1 - (1 - x)^{k - 1} = x \sum_{j = 0}^{k - 2} (1 - x)^j$. -/
theorem pachConcaveFn_eq_mul_geomSum (k : ℕ) (x : ℝ) :
    pachConcaveFn k x = x * ∑ j ∈ Finset.range (k - 1), (1 - x) ^ j := by
  rw [pachConcaveFn_def]
  have h := mul_geom_sum (1 - x) (k - 1)
  have hsub : (1 - x) - 1 = -x := by ring
  rw [hsub] at h
  linarith

/-- Monotonicity of the chord slope `pachConcaveFn k x / x` on `(0, 1]`: for `0 < x ≤ s ≤ 1`,
`pachConcaveFn k s / s ≤ pachConcaveFn k x / x`. -/
theorem pachConcaveFn_div_ge_div (k : ℕ) {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) (hs : s ≤ 1) :
    pachConcaveFn k s / s ≤ pachConcaveFn k x / x := by
  have hs_pos : 0 < s := lt_of_lt_of_le hx hxs
  rw [pachConcaveFn_eq_mul_geomSum k s, pachConcaveFn_eq_mul_geomSum k x,
    mul_div_cancel_left₀ _ hs_pos.ne', mul_div_cancel_left₀ _ hx.ne']
  exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (sub_nonneg.mpr hs) (by linarith) j

/-- Cleared-denominator chord-slope bound valid at `x = 0` as well: for `0 ≤ x ≤ s ≤ 1` and
`0 < s`, `(pachConcaveFn k s / s) * x ≤ pachConcaveFn k x`. -/
theorem mul_pachConcaveFn_le (k : ℕ) {x s : ℝ} (hx0 : 0 ≤ x) (hxs : x ≤ s) (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    (pachConcaveFn k s / s) * x ≤ pachConcaveFn k x := by
  have hdiv : pachConcaveFn k s / s = ∑ j ∈ Finset.range (k - 1), (1 - s) ^ j := by
    rw [pachConcaveFn_eq_mul_geomSum k s, mul_div_cancel_left₀ _ hs0.ne']
  rw [hdiv, pachConcaveFn_eq_mul_geomSum k x, mul_comm x _]
  exact mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (sub_nonneg.mpr hs1) (by linarith) j) hx0

end ConcaveFn

/-! ### 2. Auxiliary functions `F`, `G`, and Case 1 / Case 2 polynomials `P`, `Q` -/

section PolynomialsAndAnalyticBound

/-- The lower-bound coverage ratio $F(s) = s + \frac{1 - (1 - s)^{k - 1}}{s}(c - s^2)$. -/
noncomputable def pachF (k : ℕ) (c s : ℝ) : ℝ :=
  s + ((1 - (1 - s) ^ (k - 1)) / s) * (c - s ^ 2)

/-- Definitional expansion of `pachF`. -/
theorem pachF_def (k : ℕ) (c s : ℝ) :
    pachF k c s = s + ((1 - (1 - s) ^ (k - 1)) / s) * (c - s ^ 2) := by
  rfl

/-- The target random-graph coverage fraction $G(c) = 1 - (1 - c)^k$. -/
noncomputable def pachG (k : ℕ) (c : ℝ) : ℝ := 1 - (1 - c) ^ k

/-- Definitional expansion of `pachG`. -/
theorem pachG_def (k : ℕ) (c : ℝ) : pachG k c = 1 - (1 - c) ^ k := by
  rfl

/-- Evaluating `pachF` at $s = \sqrt{c}$ returns $\sqrt{c}$ whenever $0 \le c$. -/
theorem pachF_at_sqrt (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    pachF k c (Real.sqrt c) = Real.sqrt c := by
  rw [pachF_def, Real.sq_sqrt hc, sub_self, mul_zero, add_zero]

/-- Rewriting $F(s)$ in terms of $x = 1 - s$ for $s \neq 0$:
$F(s) = s(1 - s)^{k - 1} + c \sum_{i = 0}^{k - 2} (1 - s)^i$. -/
theorem pachF_eq_sum (k : ℕ) {c s : ℝ} (hs : s ≠ 0) :
    pachF k c s = s * (1 - s) ^ (k - 1) + c * ∑ i ∈ Finset.range (k - 1), (1 - s) ^ i := by
  have hgeom : (1 - (1 - s) ^ (k - 1)) / s = ∑ i ∈ Finset.range (k - 1), (1 - s) ^ i := by
    have h := pachConcaveFn_eq_mul_geomSum k s
    rw [pachConcaveFn_def] at h
    rw [h, mul_div_cancel_left₀ _ hs]
  have hsgeom : s * ∑ i ∈ Finset.range (k - 1), (1 - s) ^ i = 1 - (1 - s) ^ (k - 1) := by
    rw [← hgeom, mul_div_cancel₀ _ hs]
  rw [pachF_def, hgeom]
  calc s + (∑ i ∈ Finset.range (k - 1), (1 - s) ^ i) * (c - s ^ 2)
      = s - s * (s * ∑ i ∈ Finset.range (k - 1), (1 - s) ^ i) +
          c * ∑ i ∈ Finset.range (k - 1), (1 - s) ^ i := by ring
    _ = s - s * (1 - (1 - s) ^ (k - 1)) +
          c * ∑ i ∈ Finset.range (k - 1), (1 - s) ^ i := by rw [hsgeom]
    _ = s * (1 - s) ^ (k - 1) + c * ∑ i ∈ Finset.range (k - 1), (1 - s) ^ i := by ring

/-- The Case 1 polynomial $P(x) = \sum_{i=0}^{k-1} (1 - c)^{k - 1 - i} x^i - \sum_{i=0}^{k-2} x^i$.
-/
noncomputable def pachPPoly (k : ℕ) (c : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range k, C ((1 - c) ^ (k - 1 - i)) * X ^ i -
    ∑ i ∈ Finset.range (k - 1), X ^ i

/-- Definitional expansion of `pachPPoly`. -/
theorem pachPPoly_def (k : ℕ) (c : ℝ) :
    pachPPoly k c =
      ∑ i ∈ Finset.range k, C ((1 - c) ^ (k - 1 - i)) * X ^ i -
        ∑ i ∈ Finset.range (k - 1), X ^ i := by
  rfl

/-- Coefficient formula for `pachPPoly k c` when `1 ≤ k`. -/
theorem pachPPoly_coeff {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (i : ℕ) :
    (pachPPoly k c).coeff i =
      if i < k - 1 then (1 - c) ^ (k - 1 - i) - 1
      else if i = k - 1 then 1 else 0 := by
  rw [pachPPoly_def, coeff_sub, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hi1 : i < k - 1
  · have hik : i < k := by omega
    simp [hi1, hik]
  · by_cases hi2 : i = k - 1
    · have hik : i < k := by omega
      subst hi2
      simp [hik]
    · have hik : ¬ i < k := by omega
      simp [hi1, hi2, hik]

/-- `pachPPoly k c` has natural degree `k - 1` for `2 ≤ k`. -/
theorem pachPPoly_natDegree {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    (pachPPoly k c).natDegree = k - 1 := by
  have hle : (pachPPoly k c).natDegree ≤ k - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    rw [pachPPoly_coeff (by omega)]
    have h1 : ¬ N < k - 1 := by omega
    have h2 : N ≠ k - 1 := by omega
    simp [h1, h2]
  have hne : (pachPPoly k c).coeff (k - 1) ≠ 0 := by
    rw [pachPPoly_coeff (by omega)]
    simp
  exact le_antisymm hle (le_natDegree_of_ne_zero hne)

/-- `pachPPoly k c` is monic (leading coefficient `1`) for `2 ≤ k`. -/
theorem pachPPoly_leadingCoeff {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    (pachPPoly k c).leadingCoeff = 1 := by
  rw [leadingCoeff, pachPPoly_natDegree hk c, pachPPoly_coeff (by omega)]
  simp

/-- Constant term of `pachPPoly k c` for `2 ≤ k`: `P(0) = (1 - c) ^ (k - 1) - 1`. -/
theorem pachPPoly_eval_zero {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    (pachPPoly k c).eval 0 = (1 - c) ^ (k - 1) - 1 := by
  rw [← coeff_zero_eq_eval_zero, pachPPoly_coeff (by omega)]
  have h0 : 0 < k - 1 := by omega
  simp [h0]

/-- Fundamental Case 1 factorization:
$F(s) - G(c) = ((1 - c) - (1 - s)) \, P(1 - s)$ for $k \ge 2$ and $s \ne 0$. -/
theorem pachF_sub_pachG_eq_mul_pachPPoly {k : ℕ} (hk : 2 ≤ k) {c s : ℝ} (hs : s ≠ 0) :
    pachF k c s - pachG k c = ((1 - c) - (1 - s)) * (pachPPoly k c).eval (1 - s) := by
  set a : ℝ := 1 - c
  set x : ℝ := 1 - s
  have hc : c = 1 - a := by ring
  have hsx : s = 1 - x := by ring
  have heval : (pachPPoly k c).eval x =
      ∑ i ∈ Finset.range k, a ^ (k - 1 - i) * x ^ i - ∑ i ∈ Finset.range (k - 1), x ^ i := by
    simp only [pachPPoly_def, a, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hgeom2 : a ^ k - x ^ k = (a - x) * ∑ i ∈ Finset.range k, a ^ (k - 1 - i) * x ^ i := by
    have h := geom_sum₂_mul x a k
    have hcong : ∑ i ∈ Finset.range k, x ^ i * a ^ (k - 1 - i) =
        ∑ i ∈ Finset.range k, a ^ (k - 1 - i) * x ^ i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcong] at h
    linarith
  have hshift : ∑ i ∈ Finset.range (k - 1), x ^ (i + 1) =
      x ^ (k - 1) + (∑ i ∈ Finset.range (k - 1), x ^ i) - 1 := by
    have h1 := Finset.sum_range_succ' (fun j : ℕ ↦ x ^ j) (k - 1)
    have h2 := Finset.sum_range_succ (fun j : ℕ ↦ x ^ j) (k - 1)
    simp only [pow_zero] at h1
    linarith
  rw [heval, mul_sub, ← hgeom2, pachF_eq_sum k hs, pachG_def]
  have hsum_mul : x * ∑ i ∈ Finset.range (k - 1), x ^ i =
      ∑ i ∈ Finset.range (k - 1), x ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hxk : x * x ^ (k - 1) = x ^ k := by
    rw [mul_comm, ← pow_succ, show (k - 1) + 1 = k by omega]
  rw [show (1 - s : ℝ) = x from rfl, hsx, show (1 - c : ℝ) = a from rfl, hc]
  calc (1 - x) * x ^ (k - 1) + (1 - a) * ∑ i ∈ Finset.range (k - 1), x ^ i - (1 - a ^ k)
      = a ^ k - a * ∑ i ∈ Finset.range (k - 1), x ^ i +
          (x ^ (k - 1) + ∑ i ∈ Finset.range (k - 1), x ^ i - 1) - x * x ^ (k - 1) := by ring
    _ = a ^ k - a * ∑ i ∈ Finset.range (k - 1), x ^ i +
          x * ∑ i ∈ Finset.range (k - 1), x ^ i - x ^ k := by rw [← hshift, ← hsum_mul, hxk]
    _ = a ^ k - x ^ k - (a - x) * ∑ i ∈ Finset.range (k - 1), x ^ i := by ring

private lemma signVariations_replicate_same (b : SignType) (hb : b ≠ 0) :
    ∀ n : ℕ, List.signVariations (b :: List.replicate n b) = 0
  | 0 => List.signVariations_singleton b
  | n + 1 => by
      rw [List.replicate_succ, List.signVariations_cons_cons_of_ne_zero _ hb hb,
        ite_eq_left rfl, add_zero]
      exact signVariations_replicate_same b hb n

private lemma signVariations_pair_replicate {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (n : ℕ) :
    List.signVariations (a :: List.replicate (n + 1) b) = 1 := by
  have hsign : SignType.sign a ≠ SignType.sign b := by
    cases a <;> cases b <;> simp_all
  rw [List.replicate_succ, List.signVariations_cons_cons_of_ne_zero _ ha hb,
    ite_eq_right hsign, signVariations_replicate_same b hb n]

/-- Exact Descartes sign variation count of `pachPPoly k c`: for `2 ≤ k` and `0 < c < 1`,
`(pachPPoly k c).signVariations = 1`. -/
theorem pachPPoly_signVariations_eq_one {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (pachPPoly k c).signVariations = 1 := by
  have hP_ne : pachPPoly k c ≠ 0 := by
    intro h0
    have hl := pachPPoly_leadingCoeff hk c
    rw [h0, leadingCoeff_zero] at hl
    norm_num at hl
  have hdeg : (pachPPoly k c).natDegree = k - 1 := pachPPoly_natDegree hk c
  have hlist := coeffList_of_ne_zero hP_ne
  rw [hdeg, show (k - 1) + 1 = k by omega] at hlist
  have hmap : (pachPPoly k c).coeffList.map SignType.sign =
      (1 : SignType) :: List.replicate (k - 1) (-1) := by
    rw [hlist]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_reverse, List.length_range, List.length_cons,
        List.length_replicate]
      omega
    · intro j hj1 hj2
      simp only [List.length_map, List.length_reverse, List.length_range] at hj1
      rw [List.getElem_map, List.getElem_map, List.getElem_reverse, List.getElem_range]
      simp only [List.length_range]
      cases j with
      | zero =>
          simp only [Nat.sub_zero, Nat.sub_one]
          have hcoeff : (pachPPoly k c).coeff (k - 1) = 1 := by
            rw [pachPPoly_coeff (by omega)]; simp
          rw [List.getElem_cons_zero, Nat.pred_eq_sub_one, hcoeff, sign_one]
      | succ j' =>
          have hidx : k - 1 - (j' + 1) < k - 1 := by omega
          have hcoeff : (pachPPoly k c).coeff (k - 1 - (j' + 1)) =
              (1 - c) ^ (k - 1 - (k - 1 - (j' + 1))) - 1 := by
            rw [pachPPoly_coeff (by omega), ite_eq_left hidx]
          have hexp_pos : 0 < k - 1 - (k - 1 - (j' + 1)) := by omega
          have hpow_lt : (1 - c) ^ (k - 1 - (k - 1 - (j' + 1))) < 1 :=
            pow_lt_one₀ (by linarith) (by linarith) hexp_pos.ne'
          rw [hcoeff, sign_neg (sub_neg.mpr hpow_lt), List.getElem_cons_succ,
            List.getElem_replicate]
  rw [signVariations]
  have hcongr := List.signVariations_congr
    (show (pachPPoly k c).coeffList.map SignType.sign =
      ((1 : SignType) :: List.replicate (k - 1) (-1)).map SignType.sign by
        rw [hmap, List.map_cons, List.map_replicate]; simp)
  rw [hcongr]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 1 = m + 1 := ⟨k - 2, by omega⟩
  rw [hm]
  exact signVariations_pair_replicate (by decide) (by decide) (by decide) m

private lemma multiset_countP_pos_ge_two_of_two_roots {P : ℝ[X]} (hP : P ≠ 0) {r₁ r₂ : ℝ}
    (hr1_pos : 0 < r₁) (hr12 : r₁ < r₂) (hr1 : P.IsRoot r₁) (hr2 : P.IsRoot r₂) :
    2 ≤ P.roots.countP (0 < ·) := by
  have hm1 : r₁ ∈ (P.roots.filter (0 < ·)).toFinset :=
    Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hr1, hr1_pos⟩)
  have hm2 : r₂ ∈ (P.roots.filter (0 < ·)).toFinset :=
    Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hr2, lt_trans hr1_pos hr12⟩)
  have hcard2 : 2 ≤ (P.roots.filter (0 < ·)).toFinset.card :=
    Finset.one_lt_card.mpr ⟨r₁, hm1, r₂, hm2, hr12.ne⟩
  rw [Multiset.countP_eq_card_filter]
  exact hcard2.trans (Multiset.toFinset_card_le _)

/-- Exact endpoint evaluation of `pachPPoly k c` at $x_0 = 1 - \sqrt{c}$:
$P(1 - \sqrt{c}) = \frac{\sqrt{c} - G(c)}{\sqrt{c} - c}$ for `2 ≤ k` and `0 < c < 1`. -/
theorem pachPPoly_eval_one_sub_sqrt {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (pachPPoly k c).eval (1 - Real.sqrt c) = (Real.sqrt c - pachG k c) / (Real.sqrt c - c) := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsqrt_gt : c < Real.sqrt c := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
    nlinarith [sq_nonneg (Real.sqrt c - c)]
  have hden : Real.sqrt c - c ≠ 0 := sub_ne_zero.mpr hsqrt_gt.ne'
  have hfact := pachF_sub_pachG_eq_mul_pachPPoly hk (c := c) hsqrt_pos.ne'
  rw [pachF_at_sqrt k hc0.le] at hfact
  have hfac_eq : (1 - c) - (1 - Real.sqrt c) = Real.sqrt c - c := by ring
  rw [hfac_eq] at hfact
  exact eq_div_of_mul_eq hden (mul_comm ((pachPPoly k c).eval (1 - Real.sqrt c)) _ ▸ hfact.symm)

/-- For `2 ≤ k`, `0 < c < 1`, and `G(c) ≤ √c`, the polynomial `pachPPoly k c` is nonnegative at
every `x ≥ 1 - √c`, deduced via Descartes' rule of signs. -/
theorem pachPPoly_nonneg_of_ge_one_sub_sqrt {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hG : pachG k c ≤ Real.sqrt c) {x : ℝ} (hx0 : 1 - Real.sqrt c ≤ x) :
    0 ≤ (pachPPoly k c).eval x := by
  by_contra hneg
  push Not at hneg
  set P := pachPPoly k c
  have hP_ne : P ≠ 0 := by
    intro h0
    have hl := pachPPoly_leadingCoeff hk c
    dsimp only [P] at h0
    rw [h0, leadingCoeff_zero] at hl
    norm_num at hl
  have hsqrt_lt : Real.sqrt c < 1 := by
    calc Real.sqrt c < Real.sqrt 1 := Real.sqrt_lt_sqrt hc0.le hc1
      _ = 1 := Real.sqrt_one
  have hx0_pos : 0 < 1 - Real.sqrt c := sub_pos.mpr hsqrt_lt
  have hsqrt_gt : c < Real.sqrt c := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
    have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
    nlinarith
  have hPx0_nn : 0 ≤ P.eval (1 - Real.sqrt c) := by
    rw [pachPPoly_eval_one_sub_sqrt hk hc0 hc1]
    exact div_nonneg (sub_nonneg.mpr hG) (sub_pos.mpr hsqrt_gt).le
  have hP0_neg : P.eval 0 < 0 := by
    rw [pachPPoly_eval_zero hk c, sub_neg]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hx_gt : 1 - Real.sqrt c < x := by
    by_contra hle
    have heq : x = 1 - Real.sqrt c := le_antisymm (not_lt.mp hle) hx0
    linarith [heq ▸ hPx0_nn]
  have hdeg_pos : 0 < P.degree := by
    rw [degree_eq_natDegree hP_ne, pachPPoly_natDegree hk c]
    exact_mod_cast (by omega : 0 < k - 1)
  have htend := P.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos
    (by rw [pachPPoly_leadingCoeff hk c]; positivity)
  obtain ⟨M, hMx, hPM⟩ : ∃ M > x, 0 < P.eval M := by
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp htend 1
    refine ⟨max B (x + 1), by linarith [le_max_right B (x + 1)], ?_⟩
    linarith [hB (max B (x + 1)) (le_max_left B (x + 1))]
  obtain ⟨r₂, hr₂_mem, hr₂⟩ : ∃ r₂ ∈ Set.Ioo x M, P.eval r₂ = 0 := by
    have hivt := intermediate_value_Ioo hMx.le P.continuous.continuousOn
    exact hivt ⟨hneg, hPM⟩
  have hr₂_gt : 1 - Real.sqrt c < r₂ := lt_trans hx_gt hr₂_mem.1
  obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁⟩ :
      ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 - Real.sqrt c ∧ P.eval r₁ = 0 := by
    rcases hPx0_nn.eq_or_lt with hzero | hpos
    · exact ⟨1 - Real.sqrt c, hx0_pos, le_rfl, hzero.symm⟩
    · obtain ⟨r₁, hr₁_mem, hr₁⟩ :=
        intermediate_value_Ioo hx0_pos.le P.continuous.continuousOn ⟨hP0_neg, hpos⟩
      exact ⟨r₁, hr₁_mem.1, hr₁_mem.2.le, hr₁⟩
  have hcount : 2 ≤ P.roots.countP (0 < ·) :=
    multiset_countP_pos_ge_two_of_two_roots hP_ne hr₁_pos (lt_of_le_of_lt hr₁_le hr₂_gt) hr₁ hr₂
  have hdesc := P.roots_countP_pos_le_signVariations
  rw [pachPPoly_signVariations_eq_one hk hc0 hc1] at hdesc
  omega

/-- The Case 2 polynomial $Q(x) = \sqrt{c} \sum_{i=0}^{k-2} x^i - x^{k-1}$. -/
noncomputable def pachQPoly (k : ℕ) (c : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (k - 1), C (Real.sqrt c) * X ^ i - X ^ (k - 1)

/-- Definitional expansion of `pachQPoly`. -/
theorem pachQPoly_def (k : ℕ) (c : ℝ) :
    pachQPoly k c = ∑ i ∈ Finset.range (k - 1), C (Real.sqrt c) * X ^ i - X ^ (k - 1) := by
  rfl

/-- Coefficient formula for `pachQPoly k c`. -/
theorem pachQPoly_coeff (k : ℕ) (c : ℝ) (i : ℕ) :
    (pachQPoly k c).coeff i =
      if i < k - 1 then Real.sqrt c else if i = k - 1 then -1 else 0 := by
  rw [pachQPoly_def, coeff_sub, finsetSum_coeff, coeff_X_pow]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hi1 : i < k - 1
  · have hne : i ≠ k - 1 := by omega
    simp [hi1, hne]
  · by_cases hi2 : i = k - 1
    · subst hi2
      simp
    · simp [hi1, hi2]

/-- `pachQPoly k c` has natural degree `k - 1` for every `k : ℕ`. -/
theorem pachQPoly_natDegree (k : ℕ) (c : ℝ) :
    (pachQPoly k c).natDegree = k - 1 := by
  have hle : (pachQPoly k c).natDegree ≤ k - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    rw [pachQPoly_coeff]
    have h1 : ¬ N < k - 1 := by omega
    have h2 : N ≠ k - 1 := by omega
    simp [h1, h2]
  have hne : (pachQPoly k c).coeff (k - 1) ≠ 0 := by
    rw [pachQPoly_coeff]
    simp
  exact le_antisymm hle (le_natDegree_of_ne_zero hne)

/-- `pachQPoly k c` has leading coefficient `-1` for every `k : ℕ`. -/
theorem pachQPoly_leadingCoeff (k : ℕ) (c : ℝ) :
    (pachQPoly k c).leadingCoeff = -1 := by
  rw [leadingCoeff, pachQPoly_natDegree k c, pachQPoly_coeff]
  simp

/-- Constant term of `pachQPoly k c` for `2 ≤ k`: `Q(0) = √c`. -/
theorem pachQPoly_eval_zero {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    (pachQPoly k c).eval 0 = Real.sqrt c := by
  rw [← coeff_zero_eq_eval_zero, pachQPoly_coeff]
  have h0 : 0 < k - 1 := by omega
  simp [h0]

/-- Fundamental Case 2 factorization:
$F(s) - \sqrt{c} = (\sqrt{c} - s) \, Q(1 - s)$ for $0 \le c$ and $s \ne 0$. -/
theorem pachF_sub_sqrt_eq_mul_pachQPoly (k : ℕ) {c s : ℝ} (hc : 0 ≤ c) (hs : s ≠ 0) :
    pachF k c s - Real.sqrt c = (Real.sqrt c - s) * (pachQPoly k c).eval (1 - s) := by
  set x : ℝ := 1 - s
  have hgeom : s * ∑ i ∈ Finset.range (k - 1), x ^ i = 1 - x ^ (k - 1) := by
    have h := pachConcaveFn_eq_mul_geomSum k s
    rw [pachConcaveFn_def] at h
    exact h.symm
  have heval : (pachQPoly k c).eval x =
      Real.sqrt c * (∑ i ∈ Finset.range (k - 1), x ^ i) - x ^ (k - 1) := by
    simp only [pachQPoly_def, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← Finset.mul_sum]
  rw [pachF_eq_sum k hs, heval]
  calc s * x ^ (k - 1) + c * (∑ i ∈ Finset.range (k - 1), x ^ i) - Real.sqrt c
      = s * x ^ (k - 1) + (Real.sqrt c * Real.sqrt c) * (∑ i ∈ Finset.range (k - 1), x ^ i) -
          Real.sqrt c * (1 - x ^ (k - 1)) - Real.sqrt c * x ^ (k - 1) := by
        rw [Real.mul_self_sqrt hc]; ring
    _ = s * x ^ (k - 1) + (Real.sqrt c * Real.sqrt c) * (∑ i ∈ Finset.range (k - 1), x ^ i) -
          Real.sqrt c * (s * ∑ i ∈ Finset.range (k - 1), x ^ i) - Real.sqrt c * x ^ (k - 1) := by
        rw [hgeom]
    _ = (Real.sqrt c - s) *
          (Real.sqrt c * (∑ i ∈ Finset.range (k - 1), x ^ i) - x ^ (k - 1)) := by ring

/-- Exact Descartes sign variation count of `pachQPoly k c`: for `2 ≤ k` and `0 < c`,
`(pachQPoly k c).signVariations = 1`. -/
theorem pachQPoly_signVariations_eq_one {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) :
    (pachQPoly k c).signVariations = 1 := by
  have hQ_ne : pachQPoly k c ≠ 0 := by
    intro h0
    have hl := pachQPoly_leadingCoeff k c
    rw [h0, leadingCoeff_zero] at hl
    norm_num at hl
  have hdeg : (pachQPoly k c).natDegree = k - 1 := pachQPoly_natDegree k c
  have hlist := coeffList_of_ne_zero hQ_ne
  rw [hdeg, show (k - 1) + 1 = k by omega] at hlist
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hmap : (pachQPoly k c).coeffList.map SignType.sign =
      (-1 : SignType) :: List.replicate (k - 1) 1 := by
    rw [hlist]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_reverse, List.length_range, List.length_cons,
        List.length_replicate]
      omega
    · intro j hj1 hj2
      simp only [List.length_map, List.length_reverse, List.length_range] at hj1
      rw [List.getElem_map, List.getElem_map, List.getElem_reverse, List.getElem_range]
      simp only [List.length_range]
      cases j with
      | zero =>
          simp only [Nat.sub_zero, Nat.sub_one]
          have hcoeff : (pachQPoly k c).coeff (k - 1) = -1 := by
            rw [pachQPoly_coeff]; simp
          rw [List.getElem_cons_zero, Nat.pred_eq_sub_one, hcoeff,
            sign_neg (by norm_num : (-1 : ℝ) < 0)]
      | succ j' =>
          have hidx : k - 1 - (j' + 1) < k - 1 := by omega
          have hcoeff : (pachQPoly k c).coeff (k - 1 - (j' + 1)) = Real.sqrt c := by
            rw [pachQPoly_coeff, ite_eq_left hidx]
          rw [hcoeff, sign_pos hsqrt_pos, List.getElem_cons_succ, List.getElem_replicate]
  rw [signVariations]
  have hcongr := List.signVariations_congr
    (show (pachQPoly k c).coeffList.map SignType.sign =
      ((-1 : SignType) :: List.replicate (k - 1) 1).map SignType.sign by
        rw [hmap, List.map_cons, List.map_replicate]; simp)
  rw [hcongr]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 1 = m + 1 := ⟨k - 2, by omega⟩
  rw [hm]
  exact signVariations_pair_replicate (by decide) (by decide) (by decide) m

/-- Evaluation of `pachQPoly k c` at $x_0 = 1 - c$ for `0 < c`:
$Q(1 - c) = \frac{1 - (1 - c)^{k - 1}(1 + \sqrt{c})}{\sqrt{c}}$. -/
theorem pachQPoly_eval_one_sub (k : ℕ) {c : ℝ} (hc0 : 0 < c) :
    (pachQPoly k c).eval (1 - c) = (1 - (1 - c) ^ (k - 1) * (1 + Real.sqrt c)) / Real.sqrt c := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hgeom : c * ∑ i ∈ Finset.range (k - 1), (1 - c) ^ i = 1 - (1 - c) ^ (k - 1) := by
    have h := pachConcaveFn_eq_mul_geomSum k c
    rw [pachConcaveFn_def] at h
    exact h.symm
  have hsum : ∑ i ∈ Finset.range (k - 1), (1 - c) ^ i = (1 - (1 - c) ^ (k - 1)) / c :=
    eq_div_of_mul_eq hc0.ne' (mul_comm _ c ▸ hgeom)
  have heval : (pachQPoly k c).eval (1 - c) =
      Real.sqrt c * (∑ i ∈ Finset.range (k - 1), (1 - c) ^ i) - (1 - c) ^ (k - 1) := by
    simp only [pachQPoly_def, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← Finset.mul_sum]
  rw [heval, hsum]
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  field_simp [hc0.ne', hsqrt_pos.ne']
  rw [mul_sub, ← mul_assoc (Real.sqrt c), hsq]
  ring

/-- Equivalence between $Q(1 - c) \ge 0$ and the condition $\sqrt{c} \le G(c)$ for `2 ≤ k` and
`0 < c < 1`. -/
theorem pachQPoly_eval_one_sub_nonneg_iff {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 ≤ (pachQPoly k c).eval (1 - c) ↔ Real.sqrt c ≤ pachG k c := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsqrt_lt : Real.sqrt c < 1 := by
    calc Real.sqrt c < Real.sqrt 1 := Real.sqrt_lt_sqrt hc0.le hc1
      _ = 1 := Real.sqrt_one
  have h1s_pos : 0 < 1 - Real.sqrt c := sub_pos.mpr hsqrt_lt
  have hdiff_sq : (1 - Real.sqrt c) * (1 + Real.sqrt c) = 1 - c := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
    nlinarith
  rw [pachQPoly_eval_one_sub k hc0, div_nonneg_iff]
  have hq : 0 ≤ 1 - (1 - c) ^ (k - 1) * (1 + Real.sqrt c) ↔ Real.sqrt c ≤ pachG k c := by
    rw [sub_nonneg, pachG_def]
    have hpow : (1 - c) ^ k = (1 - c) ^ (k - 1) * (1 + Real.sqrt c) * (1 - Real.sqrt c) := by
      have hk1 : k = (k - 1) + 1 := by omega
      calc (1 - c) ^ k = (1 - c) ^ ((k - 1) + 1) := by rw [← hk1]
        _ = (1 - c) ^ (k - 1) * (1 - c) := pow_succ (1 - c) (k - 1)
        _ = (1 - c) ^ (k - 1) * ((1 - Real.sqrt c) * (1 + Real.sqrt c)) := by
          congr 1; exact hdiff_sq.symm
        _ = (1 - c) ^ (k - 1) * (1 + Real.sqrt c) * (1 - Real.sqrt c) := by ring
    rw [hpow]
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right h h1s_pos.le
      linarith
    · intro h
      exact le_of_mul_le_mul_right (by linarith) h1s_pos
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hq.mp h1
    · exact False.elim (not_lt_of_ge h2 hsqrt_pos)
  · intro h
    exact Or.inl ⟨hq.mpr h, hsqrt_pos.le⟩

/-- On `[0, 1 - c]`, `pachQPoly k c` is nonnegative whenever `2 ≤ k`, `0 < c < 1`, and
`√c ≤ G(c)`, deduced via Descartes' rule of signs. -/
theorem pachQPoly_nonneg_on_Icc {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hG : Real.sqrt c ≤ pachG k c) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - c) :
    0 ≤ (pachQPoly k c).eval x := by
  by_contra hneg
  push Not at hneg
  set Q := pachQPoly k c
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hl := pachQPoly_leadingCoeff k c
    dsimp only [Q] at h0
    rw [h0, leadingCoeff_zero] at hl
    norm_num at hl
  have hQ0_pos : 0 < Q.eval 0 := by
    rw [pachQPoly_eval_zero hk c]
    exact Real.sqrt_pos.mpr hc0
  have hx_pos : 0 < x := by
    by_contra hle
    have heq : x = 0 := le_antisymm (not_lt.mp hle) hx0
    linarith [heq ▸ hQ0_pos]
  have hQ1c_nn : 0 ≤ Q.eval (1 - c) :=
    (pachQPoly_eval_one_sub_nonneg_iff hk hc0 hc1).mpr hG
  have hx_lt : x < 1 - c := by
    by_contra hle
    have heq : x = 1 - c := le_antisymm hx1 (not_lt.mp hle)
    linarith [heq ▸ hQ1c_nn]
  obtain ⟨r₁, hr₁_mem, hr₁⟩ : ∃ r₁ ∈ Set.Ioo 0 x, Q.eval r₁ = 0 :=
    intermediate_value_Ioo' hx_pos.le Q.continuous.continuousOn ⟨hneg, hQ0_pos⟩
  obtain ⟨r₂, hr₂_ge, hr₂⟩ : ∃ r₂ : ℝ, x < r₂ ∧ Q.eval r₂ = 0 := by
    rcases hQ1c_nn.eq_or_lt with hzero | hpos
    · exact ⟨1 - c, hx_lt, hzero.symm⟩
    · obtain ⟨r₂, hr₂_mem, hr₂⟩ :=
        intermediate_value_Ioo hx_lt.le Q.continuous.continuousOn ⟨hneg, hpos⟩
      exact ⟨r₂, hr₂_mem.1, hr₂⟩
  have hcount : 2 ≤ Q.roots.countP (0 < ·) :=
    multiset_countP_pos_ge_two_of_two_roots hQ_ne hr₁_mem.1 (lt_trans hr₁_mem.2 hr₂_ge) hr₁ hr₂
  have hdesc := Q.roots_countP_pos_le_signVariations
  rw [pachQPoly_signVariations_eq_one hk hc0] at hdesc
  omega

/-- Main analytic lower bound: for `2 ≤ k`, `0 < c < 1`, and `s ∈ [c, √c]`,
`min (pachG k c) (Real.sqrt c) ≤ pachF k c s`. -/
theorem pachF_ge_min_pachG_sqrt {k : ℕ} (hk : 2 ≤ k) {c s : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hsc : c ≤ s) (hssqrt : s ≤ Real.sqrt c) :
    min (pachG k c) (Real.sqrt c) ≤ pachF k c s := by
  have hs_pos : 0 < s := lt_of_lt_of_le hc0 hsc
  rcases le_total (pachG k c) (Real.sqrt c) with hcase1 | hcase2
  · rw [min_eq_left hcase1, ← sub_nonneg, pachF_sub_pachG_eq_mul_pachPPoly hk hs_pos.ne']
    have hP := pachPPoly_nonneg_of_ge_one_sub_sqrt hk hc0 hc1 hcase1 (x := 1 - s) (by linarith)
    exact mul_nonneg (by linarith) hP
  · rw [min_eq_right hcase2, ← sub_nonneg,
      pachF_sub_sqrt_eq_mul_pachQPoly k hc0.le hs_pos.ne']
    have hsqrt_le : Real.sqrt c ≤ 1 := Real.sqrt_le_one.mpr hc1.le
    have hQ := pachQPoly_nonneg_on_Icc hk hc0 hc1 hcase2 (x := 1 - s) (by linarith) (by linarith)
    exact mul_nonneg (sub_nonneg.mpr hssqrt) hQ

/-- Boundary-complete analytic lower bound covering `1 ≤ k`, `0 ≤ c ≤ 1`, and `s ∈ [c, √c]`. -/
theorem pachF_ge_min_pachG_sqrt_of_nonneg {k : ℕ} (hk : 1 ≤ k) {c s : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hsc : c ≤ s) (hssqrt : s ≤ Real.sqrt c) :
    min (pachG k c) (Real.sqrt c) ≤ pachF k c s := by
  by_cases hk1 : k = 1
  · subst hk1
    have hF : pachF 1 c s = s := by simp [pachF_def]
    rw [hF]
    calc min (pachG 1 c) (Real.sqrt c) ≤ pachG 1 c := min_le_left _ _
      _ = c := by simp [pachG_def]
      _ ≤ s := hsc
  have hk2 : 2 ≤ k := by omega
  rcases hc0.eq_or_lt with rfl | hc_pos
  · have hs0 : s = 0 := le_antisymm (by simpa using hssqrt) hsc
    subst hs0
    simp [pachF_def, pachG_def]
  rcases hc1.eq_or_lt with rfl | hc_lt1
  · have hs1 : s = 1 := le_antisymm (by simpa using hssqrt) hsc
    subst hs1
    simp [pachF_def, pachG_def]
  exact pachF_ge_min_pachG_sqrt hk2 hc_pos hc_lt1 hsc hssqrt

end PolynomialsAndAnalyticBound

end Papers.arxiv_2604_27639
