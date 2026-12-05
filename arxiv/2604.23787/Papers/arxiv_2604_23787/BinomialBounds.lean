module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Hu, "A note on The asymptotic
   uniform distribution of subset sums", arXiv:2604.23787, https://arxiv.org/abs/2604.23787.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Binomial Ratio and Convex Log-Error Bounds

This module formalizes the combinatorial binomial inequalities and real-analytic convexity and
asymptotic estimates underlying Yilong Hu's proof of the asymptotic uniform distribution of
$k$-element subset sums in finite abelian groups (`arXiv:2604.23787`), proved in Lean with standard
axioms for all integers $n$ and $k$ without parity restrictions.

Given positive integers $k \le n$ and any common divisor $r \ge 2$ of $n$ and $k$, the reduced
binomial coefficient $\binom{n/r}{k/r}$ is bounded above by $\binom{\lfloor n/2 \rfloor}{\lfloor
k/2 \rfloor}$, and the ratio $\binom{\lfloor n/2 \rfloor}{\lfloor k/2 \rfloor} / \binom{n}{k}$ is
bounded above by $(k / n)^{k / 2}$. Introducing the error-bound function
$E_n(x) = n x^2 (x / n)^{x / 2}$ and its logarithm $L_n(x) = \log(n x^2 (x / n)^{x / 2})$, we
compute the exact first and second derivatives of $L_n$ on $(0, \infty)$, establish strict
convexity of $L_n$ on $[4, \infty)$, deduce that $L_n$ and $E_n$ attain their maxima over any
closed interval $[4, b]$ at the endpoints $4$ and $b$, evaluate the endpoint expressions at $x = 4$
and $x = n / 2 + 1$, and prove that
$$
  \lim_{n \to \infty} \frac{n k(n)^2 \binom{\lfloor n/2 \rfloor}{\lfloor k(n)/2 \rfloor}}
    {\binom{n}{k(n)}} = 0
$$
for every sequence $k : \mathbb{N} \to \mathbb{N}$ eventually satisfying
$4 \le k(n) \le \lfloor n / 2 \rfloor + 1$.

## Main declarations

* `Papers.arxiv_2604_23787.choose_div_le_choose_half`: for $k \le n$, $2 \le r$, $r \mid n$, and
  $r \mid k$, $\binom{n/r}{k/r} \le \binom{n/2}{k/2}$.
* `Papers.arxiv_2604_23787.choose_even_div_choose_le_pow`: algebraic even-$k$ ratio bound
  $\binom{n/2}{m} / \binom{n}{2m} \le (2m / n)^m$ for $1 \le m$ and $2m \le n$.
* `Papers.arxiv_2604_23787.choose_half_div_choose_le_rpow` and
  `Papers.arxiv_2604_23787.choose_half_le_choose_mul_rpow`: general floor-division binomial ratio
  inequality $\binom{n/2}{k/2} / \binom{n}{k} \le (k / n)^{k / 2}$ for all $1 \le k \le n$.
* `Papers.arxiv_2604_23787.choose_div_div_choose_le_rpow`: combined bound
  $\binom{n/r}{k/r} / \binom{n}{k} \le (k / n)^{k / 2}$ for common divisors $r \ge 2$ of $n, k$.
* `Papers.arxiv_2604_23787.errorBoundTerm` and `Papers.arxiv_2604_23787.logErrorBound`: the
  functions $E_n(x) = n x^2 (x / n)^{x / 2}$ and $L_n(x) = \log(n x^2 (x / n)^{x / 2})$.
* `Papers.arxiv_2604_23787.hasDerivAt_logErrorBound`,
  `Papers.arxiv_2604_23787.deriv_deriv_logErrorBound`, and
  `Papers.arxiv_2604_23787.iteratedDeriv_two_logErrorBound`: exact first and second derivatives
  of $L_n$, yielding $\frac{\mathrm{d}^2 L_n}{\mathrm{d}x^2} = \frac{1}{2x} - \frac{2}{x^2}$.
* `Papers.arxiv_2604_23787.convexOn_logErrorBound`,
  `Papers.arxiv_2604_23787.strictConvexOn_logErrorBound`,
  `Papers.arxiv_2604_23787.logErrorBound_nat_le_max_half_add_one`, and
  `Papers.arxiv_2604_23787.errorBoundTerm_nat_le_max_half_add_one`: convexity on $[4, \infty)$
  and endpoint maximum bounds on $[4, b]$, $[4, \lfloor n/2 \rfloor + 1]$, and $[4, n/2 + 1]$.
* `Papers.arxiv_2604_23787.logErrorBound_four`,
  `Papers.arxiv_2604_23787.logErrorBound_half_add_one`,
  `Papers.arxiv_2604_23787.tendsto_logErrorBound_four_atBot`, and
  `Papers.arxiv_2604_23787.tendsto_logErrorBound_half_add_one_atBot`: endpoint evaluations and
  $-\infty$ limits as $n \to \infty$.
* `Papers.arxiv_2604_23787.uniformRatioUpper` and
  `Papers.arxiv_2604_23787.tendsto_mul_sq_choose_half_div_choose_zero`: uniform upper envelope
  tending to $0$ and the asymptotic limit of $n k(n)^2 \binom{n/2}{k(n)/2} / \binom{n}{k(n)}$.

## Source correspondence

* Divisor-quotient bound $\binom{n/r}{k/r} \le \binom{n/2}{k/2}$ (`elsarticle-template-num.tex`,
  line 153): `choose_div_le_choose_half`.
* Asymptotic ratio target $\lim_{n \to \infty} n k^2 \binom{n/2}{k/2} / \binom{n}{k} = 0$
  (`elsarticle-template-num.tex`, line 154): `tendsto_mul_sq_choose_half_div_choose_zero` and
  `mul_sq_choose_half_div_choose_le_uniformRatioUpper`.
* Binomial ratio bound $\binom{n/2}{k/2} / \binom{n}{k} \le (k / n)^{k / 2}$
  (`elsarticle-template-num.tex`, line 158): `choose_half_div_choose_le_rpow`.
* Log-error definition $L_n(k)$, second derivative $\frac{1}{2k} - \frac{2}{k^2}$, convexity, and
  endpoint reduction (`elsarticle-template-num.tex`, lines 160--161): `logErrorBound`,
  `deriv_deriv_logErrorBound`, `convexOn_logErrorBound`, `strictConvexOn_logErrorBound`, and
  `logErrorBound_nat_le_max_half_add_one`.
* Endpoint evaluations and $n \to \infty$ divergence to $-\infty$ (`elsarticle-template-num.tex`,
  line 162): `logErrorBound_four`, `logErrorBound_half_add_one`,
  `tendsto_logErrorBound_four_atBot`, and `tendsto_logErrorBound_half_add_one_atBot`.

## Formalization Notes

* At the boundary point $k = 4$, the second derivative $\frac{1}{2k} - \frac{2}{k^2}$ equals $0$
  rather than being strictly positive (`deriv_deriv_logErrorBound_eq_zero_of_four`), while it is
  strictly positive on the open ray $(4, \infty)$ (`deriv_deriv_logErrorBound_pos`). Because
  positivity on the interior $(4, \infty)$ suffices for strict convexity on $[4, \infty)$, the
  paper's convexity and endpoint-maximum conclusions hold verbatim on $[4, b]$.
* Where the note remarks parenthetically on line 153 that one may assume $n$ and $k$ are even, all
  combinatorial and analytic bounds in this module are proved directly for arbitrary integer
  parities of $n$ and $k$ using floor division `n / 2` and `k / 2`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2604_23787

/-! ### Section 1: Divisor-quotient binomial monotonicity -/

/-- The central-style parameterization `(c + b).choose b` is simultaneously monotone in both
nonnegative summands `c` and `b`. -/
private theorem add_choose_mono_both {c₁ c₂ b₁ b₂ : ℕ} (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) :
    (c₁ + b₁).choose b₁ ≤ (c₂ + b₂).choose b₂ := by
  calc
    (c₁ + b₁).choose b₁ ≤ (c₂ + b₁).choose b₁ :=
      Nat.choose_le_choose b₁ (Nat.add_le_add_right hc _)
    _ = (c₂ + b₁).choose c₂ := Nat.choose_symm_add.symm
    _ ≤ (c₂ + b₂).choose c₂ := Nat.choose_le_choose c₂ (Nat.add_le_add_left hb _)
    _ = (c₂ + b₂).choose b₂ := Nat.choose_symm_add

/-- If `b₁ ≤ a₁`, `b₂ ≤ a₂`, `b₁ ≤ b₂`, and `a₁ - b₁ ≤ a₂ - b₂`, then
`a₁.choose b₁ ≤ a₂.choose b₂`. -/
private theorem choose_le_of_le_of_sub_le {a₁ b₁ a₂ b₂ : ℕ} (hba₁ : b₁ ≤ a₁) (hba₂ : b₂ ≤ a₂)
    (hb : b₁ ≤ b₂) (hsub : a₁ - b₁ ≤ a₂ - b₂) :
    a₁.choose b₁ ≤ a₂.choose b₂ := by
  rw [← Nat.sub_add_cancel hba₁, ← Nat.sub_add_cancel hba₂]
  exact add_choose_mono_both hsub hb

/-- If `r ≥ 2` divides both `n` and `k` with `k ≤ n`, then `n / r - k / r ≤ n / 2 - k / 2`. -/
private theorem div_sub_div_le_half_sub_half {n k r : ℕ} (hk : k ≤ n) (hr2 : 2 ≤ r)
    (hrn : r ∣ n) (hrk : r ∣ k) :
    n / r - k / r ≤ n / 2 - k / 2 := by
  rcases hrn with ⟨a, rfl⟩
  rcases hrk with ⟨b, rfl⟩
  have hr0 : 0 < r := by omega
  have hba : b ≤ a := Nat.le_of_mul_le_mul_left hk hr0
  rw [Nat.mul_div_cancel_left a hr0, Nat.mul_div_cancel_left b hr0]
  rcases eq_or_lt_of_le hr2 with rfl | hr3
  · omega
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · have hdiff : 3 * (a - b) ≤ r * (a - b) := Nat.mul_le_mul_right (a - b) hr3
      have hmul : r * a - r * b = r * (a - b) := (Nat.mul_sub_left_distrib r a b).symm
      omega

/-- For integers `k ≤ n` and any common divisor `r ≥ 2` of `n` and `k`, the reduced binomial
coefficient `(n / r).choose (k / r)` does not exceed `(n / 2).choose (k / 2)`. -/
theorem choose_div_le_choose_half {n k r : ℕ} (hk : k ≤ n) (hr2 : 2 ≤ r)
    (hrn : r ∣ n) (hrk : r ∣ k) :
    (n / r).choose (k / r) ≤ (n / 2).choose (k / 2) :=
  choose_le_of_le_of_sub_le (Nat.div_le_div_right hk) (Nat.div_le_div_right hk)
    (Nat.div_le_div_left hr2 (by omega)) (div_sub_div_le_half_sub_half hk hr2 hrn hrk)

/-! ### Section 2: Exact binomial ratio inequality for arbitrary parities -/

/-- Single-step absorption identity `a * (a - 1).choose (b - 1) = a.choose b * b` for positive
natural numbers `a` and `b`. -/
private theorem mul_choose_pred_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * (a - 1).choose (b - 1) = a.choose b * b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  simpa [Nat.add_comm] using Nat.add_one_mul_choose_eq a' b'

/-- Two-step absorption identity `a * (a - 1) * (a - 2).choose (b - 2) = a.choose b * b * (b - 1)`
for integers `a, b ≥ 2`. -/
private theorem mul_mul_choose_sub_two_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a * (a - 1) * (a - 2).choose (b - 2) = a.choose b * b * (b - 1) := by
  have h1 : a * (a - 1).choose (b - 1) = a.choose b * b :=
    mul_choose_pred_eq (a := a) (b := b) (by omega) (by omega)
  have h2 : (a - 1) * (a - 2).choose (b - 2) = (a - 1).choose (b - 1) * (b - 1) := by
    simpa [Nat.sub_sub] using mul_choose_pred_eq (a := a - 1) (b := b - 1) (by omega) (by omega)
  calc
    a * (a - 1) * (a - 2).choose (b - 2)
        = a * ((a - 1) * (a - 2).choose (b - 2)) := by ring
    _ = a * ((a - 1).choose (b - 1) * (b - 1)) := by rw [h2]
    _ = (a * (a - 1).choose (b - 1)) * (b - 1) := by ring
    _ = a.choose b * b * (b - 1) := by rw [h1]

/-- Even-`k` binomial ratio bound: for all integers `m ≥ 1` and `n ≥ 2 * m` (with `n` either even
or odd), `((n / 2).choose m : ℝ) / (n.choose (2 * m) : ℝ) ≤ (2 * m / n) ^ m`. -/
theorem choose_even_div_choose_le_pow {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n) :
    (((n / 2).choose m : ℕ) : ℝ) / ((n.choose (2 * m) : ℕ) : ℝ) ≤
      ((2 * (m : ℝ)) / (n : ℝ)) ^ m := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · -- Base case `m = 0` (`2 * (m + 1) = 2`, `2 ≤ n`).
      simp only [Nat.zero_add, Nat.choose_one_right, Nat.cast_one, mul_one, pow_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hchoose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos hmn
      rw [div_le_div_iff₀ hchoose_pos hn_pos]
      have h2 : n * (n - 1) = n.choose 2 * 2 := by
        simpa using mul_mul_choose_sub_two_eq (a := n) (b := 2) hmn (by omega)
      have hhalf : (n / 2) * n ≤ n.choose 2 * 2 := by
        have hle : n / 2 ≤ n - 1 := by omega
        calc
          (n / 2) * n ≤ (n - 1) * n := Nat.mul_le_mul_right n hle
          _ = n * (n - 1) := Nat.mul_comm _ _
          _ = n.choose 2 * 2 := h2
      have hcast : (((n / 2) * n : ℕ) : ℝ) ≤ ((n.choose 2 * 2 : ℕ) : ℝ) := by
        exact_mod_cast hhalf
      push_cast at hcast
      linarith
    · -- Inductive step from `(n - 2, m)` to `(n, m + 1)` where `1 ≤ m` and `2 * (m + 1) ≤ n`.
      have hn4 : 4 ≤ n := by omega
      have hmn_sub : 2 * m ≤ n - 2 := by omega
      have hstep_prev := ih hm_pos hmn_sub
      set A := n / 2
      have hA1 : 1 ≤ A := by omega
      have hA_sub : (n - 2) / 2 = A - 1 := by omega
      have hid1 : A * ((n - 2) / 2).choose m = A.choose (m + 1) * (m + 1) := by
        rw [hA_sub]
        exact mul_choose_pred_eq (a := A) (b := m + 1) hA1 (by omega)
      have hid2 : n * (n - 1) * (n - 2).choose (2 * m) =
          n.choose (2 * (m + 1)) * (2 * (m + 1)) * (2 * m + 1) := by
        simpa [Nat.mul_add] using mul_mul_choose_sub_two_eq (a := n) (b := 2 * m + 2)
          (by omega) (by omega)
      have hc1_pos : (0 : ℝ) < ((n.choose (2 * (m + 1)) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos hmn
      have hc2_pos : (0 : ℝ) < (((n - 2).choose (2 * m) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos hmn_sub
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        linarith
      have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
        linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hid1R : (A : ℝ) * ((((n - 2) / 2).choose m : ℕ) : ℝ) =
          ((A.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast hid1
      have hid2R : (n : ℝ) * ((n : ℝ) - 1) * (((n - 2).choose (2 * m) : ℕ) : ℝ) =
          ((n.choose (2 * (m + 1)) : ℕ) : ℝ) * (2 * ((m : ℝ) + 1)) * (2 * (m : ℝ) + 1) := by
        have hcast : (((n * (n - 1) * (n - 2).choose (2 * m) : ℕ)) : ℝ) =
            (((n.choose (2 * (m + 1)) * (2 * (m + 1)) * (2 * m + 1) : ℕ)) : ℝ) := by
          exact_mod_cast hid2
        have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (m := 1) (n := n) (by omega), Nat.cast_one]
        simpa [Nat.cast_mul, Nat.cast_add, hsub1] using hcast
      have hratio : (((A.choose (m + 1) : ℕ) : ℝ) / ((n.choose (2 * (m + 1)) : ℕ) : ℝ)) =
          ((2 * (A : ℝ) * (2 * (m : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (((((n - 2) / 2).choose m : ℕ) : ℝ) / (((n - 2).choose (2 * m) : ℕ) : ℝ)) := by
        rw [div_mul_div_comm,
          div_eq_div_iff hc1_pos.ne' (mul_pos (mul_pos hn_pos hn1_pos) hc2_pos).ne']
        have hkey : ((A.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) *
            ((n : ℝ) * ((n : ℝ) - 1) * (((n - 2).choose (2 * m) : ℕ) : ℝ)) =
            (A : ℝ) * ((((n - 2) / 2).choose m : ℕ) : ℝ) *
              (((n.choose (2 * (m + 1)) : ℕ) : ℝ) * (2 * ((m : ℝ) + 1)) *
                (2 * (m : ℝ) + 1)) := by
          rw [← hid1R, ← hid2R]
        apply mul_right_cancel₀ hm1_pos.ne'
        linear_combination hkey
      have h2A : 2 * (A : ℝ) ≤ (n : ℝ) := by
        have : 2 * A ≤ n := Nat.mul_div_le n 2
        exact_mod_cast this
      have hmnR : 2 * ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hfac1 : (2 * (A : ℝ) * (2 * (m : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
          (2 * ((m : ℝ) + 1)) / (n : ℝ) := by
        calc
          (2 * (A : ℝ) * (2 * (m : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 1))
              ≤ ((n : ℝ) * (2 * (m : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by gcongr
          _ = (2 * (m : ℝ) + 1) / ((n : ℝ) - 1) :=
              mul_div_mul_left (2 * (m : ℝ) + 1) ((n : ℝ) - 1) hn_pos.ne'
          _ ≤ (2 * ((m : ℝ) + 1)) / (n : ℝ) := by
              rw [div_le_div_iff₀ hn1_pos hn_pos]
              nlinarith
      have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (m := 2) (n := n) (by omega)]
        norm_num
      have hfac2 : (2 * (m : ℝ)) / ((n - 2 : ℕ) : ℝ) ≤ (2 * ((m : ℝ) + 1)) / (n : ℝ) := by
        rw [hsub2, div_le_div_iff₀ hn2_pos hn_pos]
        nlinarith
      have hprev_nonneg :
          0 ≤ ((((n - 2) / 2).choose m : ℕ) : ℝ) / (((n - 2).choose (2 * m) : ℕ) : ℝ) := by
        positivity
      calc
        (((A.choose (m + 1) : ℕ) : ℝ) / ((n.choose (2 * (m + 1)) : ℕ) : ℝ))
            = ((2 * (A : ℝ) * (2 * (m : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 1))) *
                (((((n - 2) / 2).choose m : ℕ) : ℝ) /
                  (((n - 2).choose (2 * m) : ℕ) : ℝ)) := hratio
        _ ≤ ((2 * ((m : ℝ) + 1)) / (n : ℝ)) * ((2 * (m : ℝ)) / ((n - 2 : ℕ) : ℝ)) ^ m := by
          gcongr
        _ ≤ ((2 * ((m : ℝ) + 1)) / (n : ℝ)) * ((2 * ((m : ℝ) + 1)) / (n : ℝ)) ^ m := by
          gcongr
        _ = ((2 * ((m + 1 : ℕ) : ℝ)) / (n : ℝ)) ^ (m + 1) := by
          push_cast
          rw [pow_succ']

/-- Base case `k = 1` of the binomial ratio inequality for every `n ≥ 1`. -/
private theorem choose_half_div_choose_le_rpow_one {n : ℕ} (hn : 1 ≤ n) :
    (((n / 2).choose (1 / 2) : ℕ) : ℝ) / ((n.choose 1 : ℕ) : ℝ) ≤
      ((1 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hp_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
  have h12 : (1 / 2 : ℕ) = 0 := by decide
  rw [h12, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  calc
    (1 : ℝ) / (n : ℝ) = ((1 : ℝ) / (n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((1 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le (by norm_num)

/-- Odd-`n`, odd-`k` case of the binomial ratio inequality: for `0 ≤ m ≤ N`,
`R(2 * N + 1, 2 * m + 1) ≤ ((2 * m + 1) / (2 * N + 1)) ^ ((2 * m + 1) / 2)`. -/
private theorem choose_half_div_choose_le_rpow_odd_odd {N m : ℕ} (hmN : m ≤ N) :
    ((((2 * N + 1) / 2).choose ((2 * m + 1) / 2) : ℕ) : ℝ) /
      (((2 * N + 1).choose (2 * m + 1) : ℕ) : ℝ) ≤
      (((2 * m + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simpa using choose_half_div_choose_le_rpow_one (n := 2 * N + 1) (by omega)
  · have hN_div : (2 * N + 1) / 2 = N := by omega
    have hm_div : (2 * m + 1) / 2 = m := by omega
    have h2N_div : (2 * N) / 2 = N := by omega
    rw [hN_div, hm_div]
    have hid : (2 * N + 1) * (2 * N).choose (2 * m) =
        (2 * N + 1).choose (2 * m + 1) * (2 * m + 1) :=
      Nat.add_one_mul_choose_eq (2 * N) (2 * m)
    have hc1_pos : (0 : ℝ) < (((2 * N + 1).choose (2 * m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hc2_pos : (0 : ℝ) < (((2 * N).choose (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h2N1_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
    have hidR : ((2 * N + 1 : ℕ) : ℝ) * (((2 * N).choose (2 * m) : ℕ) : ℝ) =
        (((2 * N + 1).choose (2 * m + 1) : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hid
    have hrel : (((N.choose m : ℕ) : ℝ) / (((2 * N + 1).choose (2 * m + 1) : ℕ) : ℝ)) =
        (((2 * m + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) *
          (((N.choose m : ℕ) : ℝ) / (((2 * N).choose (2 * m) : ℕ) : ℝ)) := by
      rw [div_mul_div_comm, div_eq_div_iff hc1_pos.ne' (mul_pos h2N1_pos hc2_pos).ne']
      linear_combination ((N.choose m : ℕ) : ℝ) * hidR
    have heven : (((N.choose m : ℕ) : ℝ) / (((2 * N).choose (2 * m) : ℕ) : ℝ)) ≤
        ((2 * (m : ℝ)) / ((2 * N : ℕ) : ℝ)) ^ m := by
      simpa [h2N_div] using choose_even_div_choose_le_pow (n := 2 * N) hm_pos (by omega)
    set p : ℝ := ((2 * m + 1 : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ)
    have hp_pos : 0 < p := by positivity
    have hp_le : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * N + 1))
      h2N1_pos.le
    have hbase : (2 * (m : ℝ)) / ((2 * N : ℕ) : ℝ) ≤ p := by
      dsimp [p]
      rw [div_le_div_iff₀ h2N_pos h2N1_pos]
      have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      push_cast
      nlinarith
    calc
      (((N.choose m : ℕ) : ℝ) / (((2 * N + 1).choose (2 * m + 1) : ℕ) : ℝ))
          = p * (((N.choose m : ℕ) : ℝ) / (((2 * N).choose (2 * m) : ℕ) : ℝ)) := hrel
      _ ≤ p * ((2 * (m : ℝ)) / ((2 * N : ℕ) : ℝ)) ^ m := by gcongr
      _ ≤ p * p ^ m := by gcongr
      _ = p ^ (m + 1) := (pow_succ' p m).symm
      _ = p ^ ((m + 1 : ℕ) : ℝ) := (Real.rpow_natCast p (m + 1)).symm
      _ ≤ p ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le ?_
        push_cast
        linarith

/-- Near-diagonal even-`n` case `k = 2 * N - 1` (`1 ≤ N`): the left-hand ratio equals `1 / 2`,
while Bernoulli's inequality yields `1 / 2 ≤ ((2 * N - 1) / (2 * N)) ^ ((2 * N - 1) / 2)`. -/
private theorem choose_half_div_choose_le_rpow_even_pred {N : ℕ} (hN : 1 ≤ N) :
    ((((2 * N) / 2).choose ((2 * N - 1) / 2) : ℕ) : ℝ) /
      (((2 * N).choose (2 * N - 1) : ℕ) : ℝ) ≤
      (((2 * N - 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) ^ (((2 * N - 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hdiv1 : (2 * (d + 1)) / 2 = d + 1 := by omega
  have hdiv2 : (2 * (d + 1) - 1) / 2 = d := by omega
  have hsub : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  rw [hdiv1, hdiv2, hsub, Nat.choose_succ_self_right d]
  have hc2 : (2 * (d + 1)).choose (2 * d + 1) = 2 * (d + 1) := by
    have : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    rw [this, Nat.choose_succ_self_right]
  rw [hc2]
  set N' : ℕ := d + 1
  have hN'1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast (show 1 ≤ N' by omega)
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by linarith
  have hlhs : ((N' : ℝ) / ((2 * N' : ℕ) : ℝ)) = 1 / 2 := by
    push_cast
    field_simp
  rw [hlhs]
  set p : ℝ := ((2 * d + 1 : ℕ) : ℝ) / ((2 * N' : ℕ) : ℝ)
  have hp_eq : p = 1 + (-1 / (2 * (N' : ℝ))) := by
    dsimp [p, N']
    push_cast
    field_simp
    ring
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 2 * d + 1 ≤ 2 * N'))
    (by positivity)
  have hbern : (1 : ℝ) / 2 ≤ p ^ N' := by
    have ha : (-2 : ℝ) ≤ -1 / (2 * (N' : ℝ)) := by
      have h2N : (2 : ℝ) ≤ 2 * (N' : ℝ) := by linarith
      rw [div_eq_mul_inv]
      have hinv : (2 * (N' : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hb := one_add_mul_le_pow ha N'
    rw [hp_eq]
    have hlin : (1 : ℝ) + (N' : ℝ) * (-1 / (2 * (N' : ℝ))) = 1 / 2 := by
      field_simp
      ring
    linarith
  calc
    (1 : ℝ) / 2 ≤ p ^ N' := hbern
    _ = p ^ (N' : ℝ) := (Real.rpow_natCast p N').symm
    _ ≤ p ^ (((2 * d + 1 : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le ?_
      dsimp [N']
      push_cast
      linarith

/-- Key algebraic step via Bernoulli's inequality for the inductive transition `(2N - 2, 2m + 1) →
(2N, 2m + 3)` when `m + 3 ≤ N`. -/
private theorem even_odd_step_rpow_ineq {N m : ℕ} (hmN : m + 3 ≤ N) :
    ((2 * (m : ℝ) + 3) / (2 * (N : ℝ) - 1)) *
      ((2 * (m : ℝ) + 1) / (2 * (N : ℝ) - 2)) ^ ((2 * (m : ℝ) + 1) / 2) ≤
      ((2 * (m : ℝ) + 3) / (2 * (N : ℝ))) ^ ((2 * (m : ℝ) + 3) / 2) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmNR : (m : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hmN
  set a : ℝ := (2 * (m : ℝ) + 1) / (2 * (N : ℝ) - 2)
  set b : ℝ := (2 * (m : ℝ) + 3) / (2 * (N : ℝ))
  have ha_pos : 0 < a := by
    dsimp [a]
    exact div_pos (by positivity) (by linarith)
  have hb_pos : 0 < b := by
    dsimp [b]
    exact div_pos (by positivity) (by linarith)
  have hexp_split : b ^ ((2 * (m : ℝ) + 3) / 2) = b * b ^ ((2 * (m : ℝ) + 1) / 2) := by
    have hadd : (2 * (m : ℝ) + 3) / 2 = 1 + (2 * (m : ℝ) + 1) / 2 := by ring
    rw [hadd, Real.rpow_add hb_pos, Real.rpow_one]
  rw [hexp_split]
  set u : ℝ := b / a
  have hu_pos : 0 < u := div_pos hb_pos ha_pos
  have ha_mul_u : b ^ ((2 * (m : ℝ) + 1) / 2) =
      a ^ ((2 * (m : ℝ) + 1) / 2) * u ^ ((2 * (m : ℝ) + 1) / 2) := by
    have hbu : b = a * u := by
      dsimp [u]
      exact (mul_div_cancel₀ b ha_pos.ne').symm
    rw [hbu, Real.mul_rpow ha_pos.le hu_pos.le]
  rw [ha_mul_u]
  have hcore : (2 * (N : ℝ)) / (2 * (N : ℝ) - 1) ≤ u ^ ((2 * (m : ℝ) + 1) / 2) := by
    have hlhs_nonneg : 0 ≤ (2 * (N : ℝ)) / (2 * (N : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    have hrhs_nonneg : 0 ≤ u ^ ((2 * (m : ℝ) + 1) / 2) := Real.rpow_nonneg hu_pos.le _
    rw [← abs_of_nonneg hlhs_nonneg, ← abs_of_nonneg hrhs_nonneg, ← sq_le_sq]
    have hsq_rpow : (u ^ ((2 * (m : ℝ) + 1) / 2)) ^ 2 = u ^ (2 * m + 1) := by
      rw [← Real.rpow_natCast (u ^ ((2 * (m : ℝ) + 1) / 2)) 2,
        ← Real.rpow_mul hu_pos.le]
      have hexp : ((2 * (m : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hsq_rpow]
    set x : ℝ := (2 * (N : ℝ) - 2 * (m : ℝ) - 3) / ((2 * (m : ℝ) + 1) * (N : ℝ))
    have hx_nonneg : 0 ≤ x := by
      dsimp [x]
      exact div_nonneg (by linarith) (by positivity)
    have hu_eq : u = 1 + x := by
      dsimp [u, a, b, x]
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      have hN1 : 2 * (N : ℝ) - 2 ≠ 0 := by linarith
      have hm1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hu_eq]
    have hbern := one_add_mul_le_pow (a := x) (by linarith) (2 * m + 1)
    have hbern_simp : 1 + ((2 * m + 1 : ℕ) : ℝ) * x =
        1 + (2 * (N : ℝ) - 2 * (m : ℝ) - 3) / (N : ℝ) := by
      dsimp [x]
      have hm1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      push_cast
      field_simp
    have h3 : 1 + 3 / (N : ℝ) ≤ 1 + (2 * (N : ℝ) - 2 * (m : ℝ) - 3) / (N : ℝ) := by
      have hnum : (3 : ℝ) ≤ 2 * (N : ℝ) - 2 * (m : ℝ) - 3 := by linarith
      gcongr
    have hquad : ((2 * (N : ℝ)) / (2 * (N : ℝ) - 1)) ^ 2 ≤ 1 + 3 / (N : ℝ) := by
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      have hN1 : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
      have hrw : 1 + 3 / (N : ℝ) = ((N : ℝ) + 3) / (N : ℝ) := by field_simp
      rw [div_pow, hrw, div_le_div_iff₀ (pow_pos hN1 2) hN0]
      nlinarith
    linarith
  have ha_rpow_pos : 0 < a ^ ((2 * (m : ℝ) + 1) / 2) := Real.rpow_pos_of_pos ha_pos _
  have hrel : (2 * (m : ℝ) + 3) / (2 * (N : ℝ) - 1) =
      b * ((2 * (N : ℝ)) / (2 * (N : ℝ) - 1)) := by
    dsimp [b]
    have hN0 : 2 * (N : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hrel]
  calc
    b * ((2 * (N : ℝ)) / (2 * (N : ℝ) - 1)) * a ^ ((2 * (m : ℝ) + 1) / 2)
        ≤ b * u ^ ((2 * (m : ℝ) + 1) / 2) * a ^ ((2 * (m : ℝ) + 1) / 2) := by
          gcongr
    _ = b * (a ^ ((2 * (m : ℝ) + 1) / 2) * u ^ ((2 * (m : ℝ) + 1) / 2)) := by ring

/-- Even-`n`, odd-`k` case of the binomial ratio inequality: for `0 ≤ m < N`,
`R(2 * N, 2 * m + 1) ≤ ((2 * m + 1) / (2 * N)) ^ ((2 * m + 1) / 2)`. -/
private theorem choose_half_div_choose_le_rpow_even_odd {N m : ℕ} (hmN : m < N) :
    ((((2 * N) / 2).choose ((2 * m + 1) / 2) : ℕ) : ℝ) /
      (((2 * N).choose (2 * m + 1) : ℕ) : ℝ) ≤
      (((2 * m + 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  induction m generalizing N with
  | zero =>
    simpa using choose_half_div_choose_le_rpow_one (n := 2 * N) (by omega)
  | succ m ih =>
    rcases eq_or_lt_of_le (show m + 2 ≤ N by omega) with h_eq | h_lt
    · -- Near-diagonal case `N = m + 2`, so `2 * m + 3 = 2 * N - 1`.
      subst h_eq
      have hsub : 2 * (m + 1) + 1 = 2 * (m + 2) - 1 := by omega
      rw [hsub]
      exact choose_half_div_choose_le_rpow_even_pred (N := m + 2) (by omega)
    · -- General step `m + 3 ≤ N`: reduce `(N, m + 1)` to `(N - 1, m)`.
      have hmN3 : m + 3 ≤ N := h_lt
      have hprev := ih (N := N - 1) (by omega)
      have hN_div : (2 * N) / 2 = N := by omega
      have hm1_div : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
      have hN1_div : (2 * (N - 1)) / 2 = N - 1 := by omega
      have hm_div : (2 * m + 1) / 2 = m := by omega
      rw [hN_div, hm1_div]
      rw [hN1_div, hm_div] at hprev
      have hid1 : N * (N - 1).choose m = N.choose (m + 1) * (m + 1) :=
        mul_choose_pred_eq (a := N) (b := m + 1) (by omega) (by omega)
      have hid2 : (2 * N) * (2 * N - 1) * (2 * (N - 1)).choose (2 * m + 1) =
          (2 * N).choose (2 * (m + 1) + 1) * (2 * (m + 1) + 1) * (2 * (m + 1)) := by
        have h2N2 : 2 * N - 2 = 2 * (N - 1) := by omega
        have h2m : (2 * (m + 1) + 1) - 2 = 2 * m + 1 := by omega
        have h2m1 : (2 * (m + 1) + 1) - 1 = 2 * (m + 1) := by omega
        simpa [h2N2, h2m, h2m1] using
          mul_mul_choose_sub_two_eq (a := 2 * N) (b := 2 * (m + 1) + 1) (by omega) (by omega)
      have hc1_pos : (0 : ℝ) < (((2 * N).choose (2 * (m + 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hc2_pos : (0 : ℝ) < (((2 * (N - 1)).choose (2 * m + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hid1R : (N : ℝ) * (((N - 1).choose m : ℕ) : ℝ) =
          ((N.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast hid1
      have hid2R : (2 * (N : ℝ)) * (2 * (N : ℝ) - 1) *
          (((2 * (N - 1)).choose (2 * m + 1) : ℕ) : ℝ) =
          (((2 * N).choose (2 * (m + 1) + 1) : ℕ) : ℝ) *
            (2 * (m : ℝ) + 3) * (2 * ((m : ℝ) + 1)) := by
        have hcast :
            ((((2 * N) * (2 * N - 1) * (2 * (N - 1)).choose (2 * m + 1) : ℕ)) : ℝ) =
            ((((2 * N).choose (2 * (m + 1) + 1) *
              (2 * (m + 1) + 1) * (2 * (m + 1)) : ℕ)) : ℝ) := by
          exact_mod_cast hid2
        have hsub1 : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
          rw [Nat.cast_sub (m := 1) (n := 2 * N) (by omega)]
          push_cast
          rfl
        have hcast' : (2 * (N : ℝ)) * ((2 * N - 1 : ℕ) : ℝ) *
            (((2 * (N - 1)).choose (2 * m + 1) : ℕ) : ℝ) =
            (((2 * N).choose (2 * (m + 1) + 1) : ℕ) : ℝ) *
              (2 * ((m : ℝ) + 1) + 1) * (2 * ((m : ℝ) + 1)) := by
          simpa [Nat.cast_mul, Nat.cast_add] using hcast
        rw [hsub1] at hcast'
        linarith
      have hratio :
          (((N.choose (m + 1) : ℕ) : ℝ) / (((2 * N).choose (2 * (m + 1) + 1) : ℕ) : ℝ)) =
          ((2 * (m : ℝ) + 3) / (2 * (N : ℝ) - 1)) *
            ((((N - 1).choose m : ℕ) : ℝ) / (((2 * (N - 1)).choose (2 * m + 1) : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, div_eq_div_iff hc1_pos.ne' (mul_pos h2N1_pos hc2_pos).ne']
        have hkey : ((N.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) *
            ((2 * (N : ℝ)) * (2 * (N : ℝ) - 1) *
              (((2 * (N - 1)).choose (2 * m + 1) : ℕ) : ℝ)) =
            (N : ℝ) * (((N - 1).choose m : ℕ) : ℝ) *
              ((((2 * N).choose (2 * (m + 1) + 1) : ℕ) : ℝ) *
                (2 * (m : ℝ) + 3) * (2 * ((m : ℝ) + 1))) := by
          rw [← hid1R, ← hid2R]
        apply mul_right_cancel₀ (mul_pos hN_pos hm1_pos).ne'
        linear_combination (1 / 2 : ℝ) * hkey
      have hprev_cast :
          ((((N - 1).choose m : ℕ) : ℝ) / (((2 * (N - 1)).choose (2 * m + 1) : ℕ) : ℝ)) ≤
            ((2 * (m : ℝ) + 1) / (2 * (N : ℝ) - 2)) ^ ((2 * (m : ℝ) + 1) / 2) := by
        have h2N2 : ((2 * (N - 1) : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
          rw [Nat.cast_mul, Nat.cast_sub (m := 1) (n := N) (by omega)]
          push_cast
          ring
        have h2m1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
        simpa [h2N2, h2m1] using hprev
      have hgoal_cast :
          (((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) ^
            (((2 * (m + 1) + 1 : ℕ) : ℝ) / 2) =
            ((2 * (m : ℝ) + 3) / (2 * (N : ℝ))) ^ ((2 * (m : ℝ) + 3) / 2) := by
        have h1 : ((2 * (m + 1) + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 := by push_cast; ring
        have h2 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
        rw [h1, h2]
      rw [hgoal_cast, hratio]
      calc
        ((2 * (m : ℝ) + 3) / (2 * (N : ℝ) - 1)) *
            ((((N - 1).choose m : ℕ) : ℝ) / (((2 * (N - 1)).choose (2 * m + 1) : ℕ) : ℝ))
            ≤ ((2 * (m : ℝ) + 3) / (2 * (N : ℝ) - 1)) *
                ((2 * (m : ℝ) + 1) / (2 * (N : ℝ) - 2)) ^ ((2 * (m : ℝ) + 1) / 2) := by
          gcongr
        _ ≤ ((2 * (m : ℝ) + 3) / (2 * (N : ℝ))) ^ ((2 * (m : ℝ) + 3) / 2) :=
          even_odd_step_rpow_ineq hmN3

/-- For all integers `1 ≤ k ≤ n` (without parity restrictions), the binomial ratio
`((n / 2).choose (k / 2) : ℝ) / (n.choose k : ℝ)` is at most `(k / n) ^ (k / 2)`. -/
theorem choose_half_div_choose_le_rpow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (((n / 2).choose (k / 2) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) ≤
      ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · -- `k = 2 * m` even (`1 ≤ m`).
    have hm : 1 ≤ m := by omega
    have hk_div : (2 * m) / 2 = m := by omega
    rw [hk_div]
    have hpow := choose_even_div_choose_le_pow hm hkn
    have hrpow : ((2 * (m : ℝ)) / (n : ℝ)) ^ m =
        (((2 * m : ℕ) : ℝ) / (n : ℝ)) ^ (((2 * m : ℕ) : ℝ) / 2) := by
      have hexp : (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
      push_cast
      rfl
    exact hrpow ▸ hpow
  · -- `k = 2 * m + 1` odd (`0 ≤ m`).
    rcases Nat.even_or_odd' n with ⟨N, rfl | rfl⟩
    · exact choose_half_div_choose_le_rpow_even_odd (N := N) (m := m) (by omega)
    · exact choose_half_div_choose_le_rpow_odd_odd (N := N) (m := m) (by omega)

/-- Multiplicative form of the binomial ratio inequality: for all integers `1 ≤ k ≤ n`,
`((n / 2).choose (k / 2) : ℝ) ≤ (n.choose k : ℝ) * (k / n) ^ (k / 2)`. -/
theorem choose_half_le_choose_mul_rpow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (((n / 2).choose (k / 2) : ℕ) : ℝ) ≤
      ((n.choose k : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hc_pos : (0 : ℝ) < ((n.choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  exact (div_le_iff₀' hc_pos).mp (choose_half_div_choose_le_rpow hk1 hkn)

/-- Combined divisor-quotient and power bound: for `1 ≤ k ≤ n` and any common divisor `r ≥ 2` of
`n` and `k`, `((n / r).choose (k / r) : ℝ) / (n.choose k : ℝ) ≤ (k / n) ^ (k / 2)`. -/
theorem choose_div_div_choose_le_rpow {n k r : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hr2 : 2 ≤ r) (hrn : r ∣ n) (hrk : r ∣ k) :
    (((n / r).choose (k / r) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) ≤
      ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hmono : (((n / r).choose (k / r) : ℕ) : ℝ) ≤ (((n / 2).choose (k / 2) : ℕ) : ℝ) := by
    exact_mod_cast choose_div_le_choose_half hkn hr2 hrn hrk
  have hc_nonneg : (0 : ℝ) ≤ ((n.choose k : ℕ) : ℝ) := Nat.cast_nonneg _
  exact (div_le_div_of_nonneg_right hmono hc_nonneg).trans
    (choose_half_div_choose_le_rpow hk1 hkn)

/-! ### Section 3: Error-bound term and log-error function -/

/-- The real error-bound function `errorBoundTerm n x = n * x ^ 2 * (x / n) ^ (x / 2)` controlling
`n * k ^ 2 * choose (n / 2) (k / 2) / choose n k`. -/
noncomputable def errorBoundTerm (n x : ℝ) : ℝ :=
  n * x ^ 2 * (x / n) ^ (x / 2)

/-- Definitional expansion of `errorBoundTerm`. -/
theorem errorBoundTerm_def (n x : ℝ) :
    errorBoundTerm n x = n * x ^ 2 * (x / n) ^ (x / 2) := by
  rfl

/-- `errorBoundTerm n x` is strictly positive whenever `0 < n` and `0 < x`. -/
theorem errorBoundTerm_pos {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    0 < errorBoundTerm n x := by
  rw [errorBoundTerm_def]
  exact mul_pos (mul_pos hn (pow_pos hx 2)) (Real.rpow_pos_of_pos (div_pos hx hn) _)

/-- `errorBoundTerm n x` is nonnegative whenever `0 ≤ n` and `0 ≤ x`. -/
theorem errorBoundTerm_nonneg {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) :
    0 ≤ errorBoundTerm n x := by
  rw [errorBoundTerm_def]
  exact mul_nonneg (mul_nonneg hn (sq_nonneg x)) (Real.rpow_nonneg (div_nonneg hx hn) _)

/-- For all integers `1 ≤ k ≤ n`, the scaled binomial ratio
`n * k ^ 2 * choose (n / 2) (k / 2) / choose n k` is bounded above by `errorBoundTerm n k`. -/
theorem mul_sq_choose_half_div_choose_le_errorBoundTerm {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) * (k : ℝ) ^ 2 * (((n / 2).choose (k / 2) : ℕ) : ℝ)) /
      ((n.choose k : ℕ) : ℝ) ≤ errorBoundTerm (n : ℝ) (k : ℝ) := by
  rw [errorBoundTerm_def, mul_div_assoc]
  have hfac : 0 ≤ (n : ℝ) * (k : ℝ) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (choose_half_div_choose_le_rpow hk1 hkn) hfac

/-- The logarithmic error-bound function `logErrorBound n x = log (n * x ^ 2 * (x / n) ^ (x / 2))`,
matching $L_n(k) = \log(n k^2 (k / n)^{k / 2})$. -/
noncomputable def logErrorBound (n x : ℝ) : ℝ :=
  Real.log (n * x ^ 2 * (x / n) ^ (x / 2))

/-- Definitional expansion of `logErrorBound`. -/
theorem logErrorBound_def (n x : ℝ) :
    logErrorBound n x = Real.log (n * x ^ 2 * (x / n) ^ (x / 2)) := by
  rfl

/-- `logErrorBound n x` is the natural logarithm of `errorBoundTerm n x`. -/
theorem logErrorBound_eq_log_errorBoundTerm (n x : ℝ) :
    logErrorBound n x = Real.log (errorBoundTerm n x) := by
  rfl

@[simp, grind =]
theorem exp_logErrorBound {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    Real.exp (logErrorBound n x) = errorBoundTerm n x :=
  Real.exp_log (errorBoundTerm_pos hn hx)

/-- Algebraic expansion of `logErrorBound n x` on the positive quadrant `0 < n`, `0 < x`. -/
theorem logErrorBound_eq {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    logErrorBound n x =
      Real.log n + 2 * Real.log x + (x / 2) * (Real.log x - Real.log n) := by
  rw [logErrorBound_def]
  have hxn : 0 < x / n := div_pos hx hn
  have hrpow : 0 < (x / n) ^ (x / 2) := Real.rpow_pos_of_pos hxn (x / 2)
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  rw [Real.log_mul (mul_pos hn hx2).ne' hrpow.ne', Real.log_mul hn.ne' hx2.ne',
    Real.log_pow, Real.log_rpow hxn, Real.log_div hx.ne' hn.ne']
  push_cast
  ring

/-! ### Section 4: First and second derivatives of `logErrorBound` -/

/-- Exact first derivative of `x ↦ logErrorBound n x` for `0 < n` and `0 < x`. -/
theorem hasDerivAt_logErrorBound {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    HasDerivAt (logErrorBound n) (2 / x + (Real.log x - Real.log n + 1) / 2) x := by
  have heq : logErrorBound n =ᶠ[𝓝 x]
      fun y ↦ Real.log n + 2 * Real.log y + (y / 2) * (Real.log y - Real.log n) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using logErrorBound_eq hn hy
  rw [heq.hasDerivAt_iff]
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h1 : HasDerivAt (fun _ : ℝ ↦ Real.log n) 0 x := hasDerivAt_const x (Real.log n)
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log y) (2 * x⁻¹) x := hlog.const_mul 2
  have h3a : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h3b : HasDerivAt (fun y : ℝ ↦ Real.log y - Real.log n) (x⁻¹ - 0) x :=
    hlog.sub (hasDerivAt_const x (Real.log n))
  have htot := (h1.add h2).add (h3a.mul h3b)
  convert htot using 1
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- Value of the first derivative `deriv (logErrorBound n) x` for `0 < n` and `0 < x`. -/
theorem deriv_logErrorBound {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    deriv (logErrorBound n) x = 2 / x + (Real.log x - Real.log n + 1) / 2 :=
  (hasDerivAt_logErrorBound hn hx).deriv

/-- Exact derivative of `deriv (logErrorBound n)` at `x > 0` for `n > 0`, giving
`1 / (2 * x) - 2 / x ^ 2`. -/
theorem hasDerivAt_deriv_logErrorBound {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    HasDerivAt (deriv (logErrorBound n)) (1 / (2 * x) - 2 / x ^ 2) x := by
  have heq : deriv (logErrorBound n) =ᶠ[𝓝 x]
      fun y ↦ 2 / y + (Real.log y - Real.log n + 1) / 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using deriv_logErrorBound hn hy
  rw [heq.hasDerivAt_iff]
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 / y) (2 * -(x ^ 2)⁻¹) x := by
    simpa [div_eq_mul_inv] using hinv.const_mul 2
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h2 : HasDerivAt (fun y : ℝ ↦ (Real.log y - Real.log n + 1) / 2)
      ((x⁻¹ - 0 + 0) / 2) x :=
    ((hlog.sub (hasDerivAt_const x (Real.log n))).add (hasDerivAt_const x 1)).div_const 2
  convert h1.add h2 using 1
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- Second derivative formula `deriv (deriv (logErrorBound n)) x = 1 / (2 * x) - 2 / x ^ 2` for
`0 < n` and `0 < x`. -/
theorem deriv_deriv_logErrorBound {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    deriv (deriv (logErrorBound n)) x = 1 / (2 * x) - 2 / x ^ 2 :=
  (hasDerivAt_deriv_logErrorBound hn hx).deriv

/-- Second iterated derivative formula `iteratedDeriv 2 (logErrorBound n) x = 1 / (2 * x) - 2 /
x ^ 2` for `0 < n` and `0 < x`. -/
theorem iteratedDeriv_two_logErrorBound {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    iteratedDeriv 2 (logErrorBound n) x = 1 / (2 * x) - 2 / x ^ 2 := by
  rw [iteratedDeriv_eq_iterate]
  exact deriv_deriv_logErrorBound hn hx

/-- At the left endpoint `x = 4`, the second derivative of `logErrorBound n` vanishes. -/
theorem deriv_deriv_logErrorBound_eq_zero_of_four {n : ℝ} (hn : 0 < n) :
    deriv (deriv (logErrorBound n)) 4 = 0 := by
  rw [deriv_deriv_logErrorBound hn (by norm_num)]
  norm_num

/-- For `0 < n` and `4 ≤ x`, the second derivative of `logErrorBound n` is nonnegative. -/
theorem deriv_deriv_logErrorBound_nonneg {n x : ℝ} (hn : 0 < n) (hx : 4 ≤ x) :
    0 ≤ deriv (deriv (logErrorBound n)) x := by
  have hx_pos : 0 < x := by linarith
  rw [deriv_deriv_logErrorBound hn hx_pos]
  have hrew : 1 / (2 * x) - 2 / x ^ 2 = (x - 4) / (2 * x ^ 2) := by
    field_simp
    ring
  rw [hrew]
  exact div_nonneg (by linarith) (by positivity)

/-- For `0 < n` and `4 < x`, the second derivative of `logErrorBound n` is strictly positive. -/
theorem deriv_deriv_logErrorBound_pos {n x : ℝ} (hn : 0 < n) (hx : 4 < x) :
    0 < deriv (deriv (logErrorBound n)) x := by
  have hx_pos : 0 < x := by linarith
  rw [deriv_deriv_logErrorBound hn hx_pos]
  have hrew : 1 / (2 * x) - 2 / x ^ 2 = (x - 4) / (2 * x ^ 2) := by
    field_simp
    ring
  rw [hrew]
  exact div_pos (by linarith) (by positivity)

/-! ### Section 5: Convexity and endpoint maximum principles -/

/-- `logErrorBound n` is continuous on `(0, ∞)` for every `n > 0`. -/
theorem continuousOn_logErrorBound_Ioi {n : ℝ} (hn : 0 < n) :
    ContinuousOn (logErrorBound n) (Set.Ioi 0) :=
  fun y hy ↦ (hasDerivAt_logErrorBound (x := y) hn hy).continuousAt.continuousWithinAt

private theorem Ici_four_subset_Ioi_zero : Set.Ici (4 : ℝ) ⊆ Set.Ioi 0 := fun x hx ↦ by
  change 4 ≤ x at hx
  change 0 < x
  linarith

/-- For `0 < n`, `logErrorBound n` is convex on `[4, ∞)`. -/
theorem convexOn_logErrorBound {n : ℝ} (hn : 0 < n) :
    ConvexOn ℝ (Set.Ici (4 : ℝ)) (logErrorBound n) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 4)
    ((continuousOn_logErrorBound_Ioi hn).mono Ici_four_subset_Ioi_zero) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_logErrorBound hn
      (Ici_four_subset_Ioi_zero (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (hasDerivAt_deriv_logErrorBound hn
      (Ici_four_subset_Ioi_zero (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply] using deriv_deriv_logErrorBound_nonneg hn (interior_subset hx)

/-- For `0 < n`, `logErrorBound n` is strictly convex on `[4, ∞)` because its second derivative is
strictly positive on `interior [4, ∞) = (4, ∞)`. -/
theorem strictConvexOn_logErrorBound {n : ℝ} (hn : 0 < n) :
    StrictConvexOn ℝ (Set.Ici (4 : ℝ)) (logErrorBound n) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 4)
    ((continuousOn_logErrorBound_Ioi hn).mono Ici_four_subset_Ioi_zero) ?_
  intro x hx
  rw [interior_Ici] at hx
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply] using deriv_deriv_logErrorBound_pos hn hx

/-- Endpoint maximum principle for `logErrorBound n` on `[4, b]`: for `0 < n`, `4 ≤ b`, and
`x ∈ [4, b]`, `logErrorBound n x ≤ max (logErrorBound n 4) (logErrorBound n b)`. -/
theorem logErrorBound_le_max_of_mem_Icc {n b x : ℝ} (hn : 0 < n) (hb : 4 ≤ b)
    (hx : x ∈ Set.Icc (4 : ℝ) b) :
    logErrorBound n x ≤ max (logErrorBound n 4) (logErrorBound n b) :=
  (convexOn_logErrorBound hn).le_max_of_mem_Icc (Set.mem_Ici.mpr le_rfl) hb hx

/-- Endpoint maximum principle for `errorBoundTerm n` on `[4, b]`: for `0 < n`, `4 ≤ b`, and
`x ∈ [4, b]`, `errorBoundTerm n x ≤ max (errorBoundTerm n 4) (errorBoundTerm n b)`. -/
theorem errorBoundTerm_le_max_of_mem_Icc {n b x : ℝ} (hn : 0 < n) (hb : 4 ≤ b)
    (hx : x ∈ Set.Icc (4 : ℝ) b) :
    errorBoundTerm n x ≤ max (errorBoundTerm n 4) (errorBoundTerm n b) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hb0 : 0 < b := by linarith
  have hexp : Real.exp (logErrorBound n x) ≤
      Real.exp (max (logErrorBound n 4) (logErrorBound n b)) :=
    Real.exp_le_exp.mpr (logErrorBound_le_max_of_mem_Icc hn hb hx)
  rw [exp_logErrorBound hn hx0] at hexp
  rcases le_total (logErrorBound n 4) (logErrorBound n b) with hle | hle
  · rw [max_eq_right hle, exp_logErrorBound hn hb0] at hexp
    exact hexp.trans (le_max_right _ _)
  · rw [max_eq_left hle, exp_logErrorBound hn (by norm_num)] at hexp
    exact hexp.trans (le_max_left _ _)

/-- Real-interval specialization of the endpoint bound to `[4, n / 2 + 1]` for `6 ≤ n`. -/
theorem logErrorBound_le_max_half_add_one_real {n x : ℝ} (hn : 6 ≤ n)
    (hx : x ∈ Set.Icc (4 : ℝ) (n / 2 + 1)) :
    logErrorBound n x ≤ max (logErrorBound n 4) (logErrorBound n (n / 2 + 1)) :=
  logErrorBound_le_max_of_mem_Icc (by linarith) (by linarith) hx

private theorem nat_cast_pos_of_range {n k : ℕ} (hk_lo : 4 ≤ k) (hk_hi : k ≤ n / 2 + 1) :
    (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast (show 0 < n by omega)

private theorem cast_le_real_half_add_one {n k : ℕ} (hk_hi : k ≤ n / 2 + 1) :
    (k : ℝ) ≤ (n : ℝ) / 2 + 1 := by
  have h2R : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
  have hkR : (k : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hk_hi
  push_cast at hkR
  linarith

/-- Integer-argument endpoint bound at the floor endpoint `⌊n / 2⌋ + 1`: for `4 ≤ k ≤ n / 2 + 1`,
`logErrorBound n k ≤ max (logErrorBound n 4) (logErrorBound n (⌊n / 2⌋ + 1))`. -/
theorem logErrorBound_nat_le_max_floor {n k : ℕ} (hk_lo : 4 ≤ k) (hk_hi : k ≤ n / 2 + 1) :
    logErrorBound (n : ℝ) (k : ℝ) ≤
      max (logErrorBound (n : ℝ) 4) (logErrorBound (n : ℝ) ((n / 2 + 1 : ℕ) : ℝ)) :=
  logErrorBound_le_max_of_mem_Icc (nat_cast_pos_of_range hk_lo hk_hi)
    (by exact_mod_cast le_trans hk_lo hk_hi) ⟨by exact_mod_cast hk_lo, by exact_mod_cast hk_hi⟩

/-- Non-logarithmic integer-argument endpoint bound at the floor endpoint `⌊n / 2⌋ + 1`. -/
theorem errorBoundTerm_nat_le_max_floor {n k : ℕ} (hk_lo : 4 ≤ k) (hk_hi : k ≤ n / 2 + 1) :
    errorBoundTerm (n : ℝ) (k : ℝ) ≤
      max (errorBoundTerm (n : ℝ) 4) (errorBoundTerm (n : ℝ) ((n / 2 + 1 : ℕ) : ℝ)) :=
  errorBoundTerm_le_max_of_mem_Icc (nat_cast_pos_of_range hk_lo hk_hi)
    (by exact_mod_cast le_trans hk_lo hk_hi) ⟨by exact_mod_cast hk_lo, by exact_mod_cast hk_hi⟩

/-- Integer-argument endpoint bound at the real endpoint `(n : ℝ) / 2 + 1`: for natural numbers
`n, k` with `4 ≤ k ≤ n / 2 + 1`,
`logErrorBound n k ≤ max (logErrorBound n 4) (logErrorBound n ((n : ℝ) / 2 + 1))`. -/
theorem logErrorBound_nat_le_max_half_add_one {n k : ℕ} (hk_lo : 4 ≤ k)
    (hk_hi : k ≤ n / 2 + 1) :
    logErrorBound (n : ℝ) (k : ℝ) ≤
      max (logErrorBound (n : ℝ) 4) (logErrorBound (n : ℝ) ((n : ℝ) / 2 + 1)) := by
  have hk_loR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hk_hiR : (k : ℝ) ≤ (n : ℝ) / 2 + 1 := cast_le_real_half_add_one hk_hi
  exact logErrorBound_le_max_of_mem_Icc (nat_cast_pos_of_range hk_lo hk_hi)
    (le_trans hk_loR hk_hiR) ⟨hk_loR, hk_hiR⟩

/-- Non-logarithmic integer-argument endpoint bound at the real endpoint `(n : ℝ) / 2 + 1`: for
natural numbers `n, k` with `4 ≤ k ≤ n / 2 + 1`,
`errorBoundTerm n k ≤ max (errorBoundTerm n 4) (errorBoundTerm n ((n : ℝ) / 2 + 1))`. -/
theorem errorBoundTerm_nat_le_max_half_add_one {n k : ℕ} (hk_lo : 4 ≤ k)
    (hk_hi : k ≤ n / 2 + 1) :
    errorBoundTerm (n : ℝ) (k : ℝ) ≤
      max (errorBoundTerm (n : ℝ) 4) (errorBoundTerm (n : ℝ) ((n : ℝ) / 2 + 1)) := by
  have hk_loR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hk_hiR : (k : ℝ) ≤ (n : ℝ) / 2 + 1 := cast_le_real_half_add_one hk_hi
  exact errorBoundTerm_le_max_of_mem_Icc (nat_cast_pos_of_range hk_lo hk_hi)
    (le_trans hk_loR hk_hiR) ⟨hk_loR, hk_hiR⟩

/-! ### Section 6: Endpoint identities and asymptotic limits as `n → ∞` -/

/-- At `x = 4` and `n > 0`, `errorBoundTerm n 4 = 256 / n`. -/
theorem errorBoundTerm_four {n : ℝ} (hn : 0 < n) :
    errorBoundTerm n 4 = 256 / n := by
  rw [errorBoundTerm_def]
  have hexp : (4 : ℝ) / 2 = (2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_two]
  have hn0 : n ≠ 0 := hn.ne'
  field_simp
  norm_num

/-- At `x = 4` and `n > 0`, `logErrorBound n 4 = log (256 / n)`. -/
theorem logErrorBound_four {n : ℝ} (hn : 0 < n) :
    logErrorBound n 4 = Real.log (256 / n) := by
  rw [logErrorBound_eq_log_errorBoundTerm, errorBoundTerm_four hn]

/-- At `x = n / 2 + 1` and `n > 0`,
`errorBoundTerm n (n / 2 + 1) = n * ((n + 2) / 2) ^ 2 * ((n + 2) / (2 * n)) ^ ((n + 2) / 4)`. -/
theorem errorBoundTerm_half_add_one {n : ℝ} (hn : 0 < n) :
    errorBoundTerm n (n / 2 + 1) =
      n * ((n + 2) / 2) ^ 2 * ((n + 2) / (2 * n)) ^ ((n + 2) / 4) := by
  rw [errorBoundTerm_def]
  have hn0 : n ≠ 0 := hn.ne'
  have h1 : n / 2 + 1 = (n + 2) / 2 := by ring
  have h2 : (n / 2 + 1) / n = (n + 2) / (2 * n) := by field_simp
  have h3 : (n / 2 + 1) / 2 = (n + 2) / 4 := by ring
  rw [h2, h3, h1]

/-- At `x = n / 2 + 1` and `n > 0`,
`logErrorBound n (n / 2 + 1) = log (n * ((n + 2) / 2) ^ 2 * ((n + 2) / (2 * n)) ^ ((n + 2) / 4))`.
-/
theorem logErrorBound_half_add_one {n : ℝ} (hn : 0 < n) :
    logErrorBound n (n / 2 + 1) =
      Real.log (n * ((n + 2) / 2) ^ 2 * ((n + 2) / (2 * n)) ^ ((n + 2) / 4)) := by
  rw [logErrorBound_eq_log_errorBoundTerm, errorBoundTerm_half_add_one hn]

/-- Helper converting `f n → 0` with `f n > 0` eventually into `log (f n) → -∞`. -/
private theorem tendsto_log_atBot_of_tendsto_zero_of_pos {f : ℕ → ℝ}
    (hf0 : Filter.Tendsto f Filter.atTop (nhds 0))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < f n) :
    Filter.Tendsto (fun n ↦ Real.log (f n)) Filter.atTop Filter.atBot :=
  Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf0 hpos)

/-- As `n → ∞`, `errorBoundTerm n 4 = 256 / n` tends to `0`. -/
theorem tendsto_errorBoundTerm_four_zero :
    Filter.Tendsto (fun n : ℕ ↦ errorBoundTerm (n : ℝ) 4) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (256 : ℝ) / (n : ℝ) ^ 1) Filter.atTop (nhds 0) :=
    tendsto_const_div_pow 256 1 one_ne_zero
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [pow_one, errorBoundTerm_four hn_pos]

/-- As `n → ∞`, `logErrorBound n 4` tends to `-∞`. -/
theorem tendsto_logErrorBound_four_atBot :
    Filter.Tendsto (fun n : ℕ ↦ logErrorBound (n : ℝ) 4) Filter.atTop Filter.atBot := by
  refine tendsto_log_atBot_of_tendsto_zero_of_pos tendsto_errorBoundTerm_four_zero ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact errorBoundTerm_pos (by exact_mod_cast hn) (by norm_num)

/-- Exponential-polynomial upper bound for `errorBoundTerm n (n / 2 + 1)` when `6 ≤ n`:
`errorBoundTerm n (n / 2 + 1) ≤ n ^ 3 * ((2 / 3) ^ (1 / 4)) ^ n`. -/
private theorem errorBoundTerm_half_add_one_le_geom {n : ℕ} (hn6 : 6 ≤ n) :
    errorBoundTerm (n : ℝ) ((n : ℝ) / 2 + 1) ≤
      (n : ℝ) ^ 3 * ((2 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  rw [errorBoundTerm_half_add_one hn_pos]
  have hpoly : (n : ℝ) * (((n : ℝ) + 2) / 2) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have hle : ((n : ℝ) + 2) / 2 ≤ (n : ℝ) := by linarith
    have hsq : (((n : ℝ) + 2) / 2) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    calc
      (n : ℝ) * (((n : ℝ) + 2) / 2) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := by gcongr
      _ = (n : ℝ) ^ 3 := by ring
  have hbase_le : ((n : ℝ) + 2) / (2 * (n : ℝ)) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpow_le : (((n : ℝ) + 2) / (2 * (n : ℝ))) ^ (((n : ℝ) + 2) / 4) ≤
      ((2 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
    calc
      (((n : ℝ) + 2) / (2 * (n : ℝ))) ^ (((n : ℝ) + 2) / 4)
          ≤ (2 / 3 : ℝ) ^ (((n : ℝ) + 2) / 4) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      _ ≤ (2 / 3 : ℝ) ^ ((n : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = ((2 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1
            ring
  have hrpow_nonneg :
      0 ≤ (((n : ℝ) + 2) / (2 * (n : ℝ))) ^ (((n : ℝ) + 2) / 4) := by positivity
  exact mul_le_mul hpoly hpow_le hrpow_nonneg (by positivity)

/-- As `n → ∞`, `errorBoundTerm n (n / 2 + 1)` tends to `0`. -/
theorem tendsto_errorBoundTerm_half_add_one_zero :
    Filter.Tendsto (fun n : ℕ ↦ errorBoundTerm (n : ℝ) ((n : ℝ) / 2 + 1))
      Filter.atTop (nhds 0) := by
  set r : ℝ := (2 / 3 : ℝ) ^ ((1 : ℝ) / 4)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 3 hr0 hr1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      errorBoundTerm_nonneg (Nat.cast_nonneg n) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 6] with n hn6
    exact errorBoundTerm_half_add_one_le_geom hn6

/-- As `n → ∞`, `logErrorBound n (n / 2 + 1)` tends to `-∞`. -/
theorem tendsto_logErrorBound_half_add_one_atBot :
    Filter.Tendsto (fun n : ℕ ↦ logErrorBound (n : ℝ) ((n : ℝ) / 2 + 1))
      Filter.atTop Filter.atBot := by
  refine tendsto_log_atBot_of_tendsto_zero_of_pos tendsto_errorBoundTerm_half_add_one_zero ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact errorBoundTerm_pos (by exact_mod_cast hn) (by positivity)

/-- Uniform upper envelope `max (errorBoundTerm n 4) (errorBoundTerm n (n / 2 + 1))` depending only
on `n`, bounding `n * k ^ 2 * choose (n / 2) (k / 2) / choose n k` uniformly over all integers `k`
with `4 ≤ k ≤ n / 2 + 1`. -/
noncomputable def uniformRatioUpper (n : ℕ) : ℝ :=
  max (errorBoundTerm (n : ℝ) 4) (errorBoundTerm (n : ℝ) ((n : ℝ) / 2 + 1))

/-- Definitional expansion of `uniformRatioUpper`. -/
theorem uniformRatioUpper_def (n : ℕ) :
    uniformRatioUpper n =
      max (errorBoundTerm (n : ℝ) 4) (errorBoundTerm (n : ℝ) ((n : ℝ) / 2 + 1)) := by
  rfl

/-- `uniformRatioUpper n` is nonnegative for every `n : ℕ`. -/
theorem uniformRatioUpper_nonneg (n : ℕ) : 0 ≤ uniformRatioUpper n :=
  le_trans (errorBoundTerm_nonneg (Nat.cast_nonneg n) (by positivity)) (le_max_left _ _)

/-- The uniform upper envelope `uniformRatioUpper n` tends to `0` as `n → ∞`. -/
theorem tendsto_uniformRatioUpper_zero :
    Filter.Tendsto uniformRatioUpper Filter.atTop (nhds 0) := by
  unfold uniformRatioUpper
  simpa only [max_self] using
    tendsto_errorBoundTerm_four_zero.max tendsto_errorBoundTerm_half_add_one_zero

/-- Uniform upper bound over `4 ≤ k ≤ n / 2 + 1`:
`n * k ^ 2 * choose (n / 2) (k / 2) / choose n k ≤ uniformRatioUpper n`. -/
theorem mul_sq_choose_half_div_choose_le_uniformRatioUpper {n k : ℕ}
    (hk_lo : 4 ≤ k) (hk_hi : k ≤ n / 2 + 1) :
    ((n : ℝ) * (k : ℝ) ^ 2 * (((n / 2).choose (k / 2) : ℕ) : ℝ)) /
      ((n.choose k : ℕ) : ℝ) ≤ uniformRatioUpper n := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  exact (mul_sq_choose_half_div_choose_le_errorBoundTerm hk1 hkn).trans
    (errorBoundTerm_nat_le_max_half_add_one hk_lo hk_hi)

/-- Uniform asymptotic limit: for any sequence `k : ℕ → ℕ` eventually satisfying `4 ≤ k n` and
`k n ≤ n / 2 + 1`, the scaled binomial ratio
`n * (k n) ^ 2 * choose (n / 2) (k n / 2) / choose n (k n)` tends to `0` as `n → ∞`. -/
theorem tendsto_mul_sq_choose_half_div_choose_zero (k : ℕ → ℕ)
    (hk_lo : ∀ᶠ n in Filter.atTop, 4 ≤ k n)
    (hk_hi : ∀ᶠ n in Filter.atTop, k n ≤ n / 2 + 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (k n : ℝ) ^ 2 * (((n / 2).choose (k n / 2) : ℕ) : ℝ)) /
        ((n.choose (k n) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tendsto_uniformRatioUpper_zero ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [hk_lo, hk_hi] with n hlo hhi
    exact mul_sq_choose_half_div_choose_le_uniformRatioUpper hlo hhi

/-- Companion asymptotic limit with linear `k n` factor: for any sequence `k : ℕ → ℕ` eventually
satisfying `4 ≤ k n ≤ n / 2 + 1`, `n * k n * choose (n / 2) (k n / 2) / choose n (k n) → 0`. -/
theorem tendsto_mul_choose_half_div_choose_zero (k : ℕ → ℕ)
    (hk_lo : ∀ᶠ n in Filter.atTop, 4 ≤ k n)
    (hk_hi : ∀ᶠ n in Filter.atTop, k n ≤ n / 2 + 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (k n : ℝ) * (((n / 2).choose (k n / 2) : ℕ) : ℝ)) /
        ((n.choose (k n) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_mul_sq_choose_half_div_choose_zero k hk_lo hk_hi) ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [hk_lo] with n hlo
    have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (by omega : 1 ≤ k n)
    have hsq : (k n : ℝ) ≤ (k n : ℝ) ^ 2 := by nlinarith
    have hc_nonneg : (0 : ℝ) ≤ ((n.choose (k n) : ℕ) : ℝ) := Nat.cast_nonneg _
    apply div_le_div_of_nonneg_right _ hc_nonneg
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)) (Nat.cast_nonneg _)

end Papers.arxiv_2604_23787
