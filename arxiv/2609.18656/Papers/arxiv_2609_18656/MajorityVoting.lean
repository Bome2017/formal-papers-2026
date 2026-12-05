module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Majority Voting Bias and Counterexample Objectives for SSVR-MV

This module formalizes the local STORM recursion, bounded-radius randomized sign operator,
three-worker majority polynomial, concrete one-dimensional counterexample objectives, and
conditional expected majority-vote estimates from Section 3.1 (`main_algorithm.tex`) and
Appendix A (`additional_results.tex`) of *Revisiting Distributed Sign-Based Variance Reduction*
(Wei Jiang, Zechao Li, Lijun Zhang, `arXiv:2609.18656v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_18656.ssvrMvStormStep`, `ssvrMvStormTrace`, `ssvrMvStormTrace_eq_exact`:
  local STORM variance-reduced estimator recursion and its exactness under a deterministic oracle.
* `ssvrMvSignProbPos`, `ssvrMvSignProbNeg`, `ssvrMvSignProb`, `ssvrMvBoolSign`,
  `sum_ssvrMvSignProb_mul_ssvrMvBoolSign`: bounded-radius coordinatewise randomized sign $S_R(v)$
  and its unbiasedness.
* `majorityPoly3`, `majorityPoly3_eq_if_nonneg`, `sum_majorityPoly3_ssvrMvBoolSign`,
  `majorityPoly3_zero_mean_triple`: three-worker majority polynomial, expected majority vote
  identity, and zero-mean cubic bias identity $(u, u, -2u) \mapsto u^3$.
* `majObj12`, `majObj3`, `majAvgObj`, `majDeriv12`, `majDeriv3`, `majAvgDeriv`, `majObj`,
  `majObjDeriv`: concrete three-worker one-dimensional objectives with lower bounds
  $-\frac{1}{2}\log 2$, gradient bound $G = 1$, $1/2$-smoothness, and global minimizer $x = 0$.
* `majExpectedVote`, `majSlope`, `majSlope_bounds`, `abs_majExpectedVote_sub_zero_le`,
  `neg_one_le_mul_majExpectedVote`: conditional expected majority vote $M(x)$, slope bound
  $0 < dM/dh \le 771/2048$, Lipschitz bound $|M(x) - 1/4096| \le (771/2048)|h(x)|$, and
  unbounded-iterate drift inequality $x M(x) \ge -1$.

## Source correspondence

* `main_algorithm.tex`, Eq. (10),
  `additional_results.tex`: `ssvrMvStormStep`, `ssvrMvStormTrace`, `ssvrMvStormTrace_eq_exact`.
* `main_algorithm.tex`, Eq. (11):
  `ssvrMvSignProbPos`, `ssvrMvSignProbNeg`, `ssvrMvSignProb`, `ssvrMvBoolSign`,
  `sum_ssvrMvSignProb_mul_ssvrMvBoolSign`.
* `main_algorithm.tex`, Eqs. (13)–(14): `majorityPoly3`,
  `majorityPoly3_eq_if_nonneg`, `sum_majorityPoly3_ssvrMvBoolSign`, `avg_zero_mean_triple`,
  `majorityPoly3_zero_mean_triple`.
* `additional_results.tex`, Eqs. (A.1)–(A.4): `majObj12`, `majObj3`, `majAvgObj`, `majObj`,
  `majObjDeriv`,
  `majSignProduct_expand`, `majExpectedVote`, `majSlope_bounds`, `abs_majExpectedVote_sub_zero_le`,
  `neg_one_le_mul_majExpectedVote`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_18656

/-! ### 1. SSVR-MV Local STORM Recursion -/

/-- One step of the local STORM variance-reduced estimator recursion:
$v_t = g(x_t; \xi_t) + (1 - \beta)(v_{t-1} - g(x_{t-1}; \xi_t))$. -/
def ssvrMvStormStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (gCurr vPrev gPrev : E) : E :=
  gCurr + (1 - β) • (vPrev - gPrev)

theorem ssvrMvStormStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (gCurr vPrev gPrev : E) :
    ssvrMvStormStep β gCurr vPrev gPrev = gCurr + (1 - β) • (vPrev - gPrev) := by rfl

/-- When the previous estimator equals the previous gradient at the same sample, one step of the
local STORM recursion returns the current gradient. -/
theorem ssvrMvStormStep_exact {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (gCurr vPrev gPrev : E) (h : vPrev = gPrev) :
    ssvrMvStormStep β gCurr vPrev gPrev = gCurr := by
  subst h; simp [ssvrMvStormStep_def]

@[simp, grind =]
theorem ssvrMvStormStep_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (gCurr gPrev : E) :
    ssvrMvStormStep β gCurr gPrev gPrev = gCurr :=
  ssvrMvStormStep_exact β gCurr gPrev gPrev rfl

/-- Full trace of the local STORM recursion initialized at `v₀` with current and previous sample
gradient sequences `gCurr` and `gPrev`. -/
def ssvrMvStormTrace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (v₀ : E) (gCurr gPrev : ℕ → E) : ℕ → E
  | 0 => v₀
  | t + 1 => ssvrMvStormStep β (gCurr t) (ssvrMvStormTrace β v₀ gCurr gPrev t) (gPrev t)

@[simp, grind =]
theorem ssvrMvStormTrace_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (v₀ : E) (gCurr gPrev : ℕ → E) :
    ssvrMvStormTrace β v₀ gCurr gPrev 0 = v₀ := by rfl

@[simp, grind =]
theorem ssvrMvStormTrace_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (v₀ : E) (gCurr gPrev : ℕ → E) (t : ℕ) :
    ssvrMvStormTrace β v₀ gCurr gPrev (t + 1) =
      ssvrMvStormStep β (gCurr t) (ssvrMvStormTrace β v₀ gCurr gPrev t) (gPrev t) := by rfl

/-- Under a deterministic exact gradient oracle `f'` and exact initialization `v₀ = f' (x 0)`, the
local STORM trace equals `f' (x t)` at every iteration `t` and for every `β : ℝ`. -/
@[simp]
theorem ssvrMvStormTrace_eq_exact {α E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (f' : α → E) (x : ℕ → α) (t : ℕ) :
    ssvrMvStormTrace β (f' (x 0)) (fun s ↦ f' (x (s + 1))) (fun s ↦ f' (x s)) t = f' (x t) := by
  induction t with
  | zero => exact ssvrMvStormTrace_zero _ _ _ _
  | succ t ih => simp [ih]

/-- Any sequence satisfying the exact-oracle local STORM update stays equal to `f' (x t)`. -/
theorem ssvrMvStormStep_inductive_exact {α E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (f' : α → E) (x : ℕ → α) (v : ℕ → E)
    (h0 : v 0 = f' (x 0))
    (hstep : ∀ t, v (t + 1) = ssvrMvStormStep β (f' (x (t + 1))) (v t) (f' (x t))) (t : ℕ) :
    v t = f' (x t) := by
  induction t with
  | zero => exact h0
  | succ t ih => rw [hstep t, ih, ssvrMvStormStep_self]

/-! ### 2. Bounded-Radius Coordinatewise Randomized Sign $S_R(v)$ -/

/-- Coordinatewise probability of drawing $+1$ in the bounded-radius randomized sign operator
$S_R(v)$: $(1 + v / R) / 2$. -/
def ssvrMvSignProbPos (R v : ℝ) : ℝ :=
  (1 + v / R) / 2

/-- Coordinatewise probability of drawing $-1$ in the bounded-radius randomized sign operator
$S_R(v)$: $(1 - v / R) / 2$. -/
def ssvrMvSignProbNeg (R v : ℝ) : ℝ :=
  (1 - v / R) / 2

/-- Probability distribution on `Bool` (`true` for $+1$, `false` for $-1$) for a coordinate of
the bounded-radius randomized sign operator $S_R(v)$. -/
def ssvrMvSignProb (R v : ℝ) (b : Bool) : ℝ :=
  if b then ssvrMvSignProbPos R v else ssvrMvSignProbNeg R v

/-- Real sign encoding of a Boolean draw: `true ↦ 1`, `false ↦ -1`. -/
def ssvrMvBoolSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem ssvrMvSignProbPos_def (R v : ℝ) : ssvrMvSignProbPos R v = (1 + v / R) / 2 := by rfl
theorem ssvrMvSignProbNeg_def (R v : ℝ) : ssvrMvSignProbNeg R v = (1 - v / R) / 2 := by rfl
theorem ssvrMvSignProb_def (R v : ℝ) (b : Bool) :
    ssvrMvSignProb R v b = if b then ssvrMvSignProbPos R v else ssvrMvSignProbNeg R v := by rfl
@[simp, grind =] theorem ssvrMvSignProb_true (R v : ℝ) :
    ssvrMvSignProb R v true = ssvrMvSignProbPos R v := by rfl
@[simp, grind =] theorem ssvrMvSignProb_false (R v : ℝ) :
    ssvrMvSignProb R v false = ssvrMvSignProbNeg R v := by rfl
theorem ssvrMvBoolSign_def (b : Bool) : ssvrMvBoolSign b = if b then 1 else -1 := by rfl
@[simp, grind =] theorem ssvrMvBoolSign_true : ssvrMvBoolSign true = 1 := by rfl
@[simp, grind =] theorem ssvrMvBoolSign_false : ssvrMvBoolSign false = -1 := by rfl

theorem ssvrMvBoolSign_eq_one_or_neg_one (b : Bool) :
    ssvrMvBoolSign b = 1 ∨ ssvrMvBoolSign b = -1 := by cases b <;> simp

@[simp, grind =] theorem ssvrMvBoolSign_sq (b : Bool) : (ssvrMvBoolSign b) ^ 2 = 1 := by
  cases b <;> norm_num

@[simp, grind =] theorem abs_ssvrMvBoolSign (b : Bool) : |ssvrMvBoolSign b| = 1 := by
  cases b <;> norm_num

theorem ssvrMvSignProbPos_nonneg {R v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) :
    0 ≤ ssvrMvSignProbPos R v := by
  rw [ssvrMvSignProbPos_def]
  have : -1 ≤ v / R := by rw [le_div_iff₀ hR]; linarith [(abs_le.mp hv).1]
  linarith

theorem ssvrMvSignProbNeg_nonneg {R v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) :
    0 ≤ ssvrMvSignProbNeg R v := by
  rw [ssvrMvSignProbNeg_def]
  have : v / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith [(abs_le.mp hv).2]
  linarith

theorem ssvrMvSignProb_nonneg {R v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) (b : Bool) :
    0 ≤ ssvrMvSignProb R v b := by
  cases b
  · exact ssvrMvSignProbNeg_nonneg hR hv
  · exact ssvrMvSignProbPos_nonneg hR hv

@[simp, grind =] theorem ssvrMvSignProbPos_add_ssvrMvSignProbNeg (R v : ℝ) :
    ssvrMvSignProbPos R v + ssvrMvSignProbNeg R v = 1 := by
  simp only [ssvrMvSignProbPos_def, ssvrMvSignProbNeg_def]; ring

@[grind =] theorem sum_ssvrMvSignProb (R v : ℝ) : ∑ b : Bool, ssvrMvSignProb R v b = 1 := by
  rw [Fintype.sum_bool, ssvrMvSignProb_true, ssvrMvSignProb_false,
    ssvrMvSignProbPos_add_ssvrMvSignProbNeg]

theorem ssvrMvSignProbPos_le_one {R v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) :
    ssvrMvSignProbPos R v ≤ 1 := by
  linarith [ssvrMvSignProbNeg_nonneg hR hv, ssvrMvSignProbPos_add_ssvrMvSignProbNeg R v]

theorem ssvrMvSignProbNeg_le_one {R v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) :
    ssvrMvSignProbNeg R v ≤ 1 := by
  linarith [ssvrMvSignProbPos_nonneg hR hv, ssvrMvSignProbPos_add_ssvrMvSignProbNeg R v]

theorem ssvrMvSignProb_le_one {R v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) (b : Bool) :
    ssvrMvSignProb R v b ≤ 1 := by
  cases b
  · exact ssvrMvSignProbNeg_le_one hR hv
  · exact ssvrMvSignProbPos_le_one hR hv

/-- Unbiasedness of the bounded-radius randomized sign operator $S_R(v)$:
$\mathbb{E}[S_R(v)] = v / R$. -/
theorem sum_ssvrMvSignProb_mul_ssvrMvBoolSign (R v : ℝ) :
    ∑ b : Bool, ssvrMvSignProb R v b * ssvrMvBoolSign b = v / R := by
  rw [Fintype.sum_bool]
  simp only [ssvrMvSignProb_true, ssvrMvSignProb_false, ssvrMvBoolSign_true, ssvrMvBoolSign_false,
    ssvrMvSignProbPos_def, ssvrMvSignProbNeg_def]; ring

/-! ### 3. Three-Worker Majority Polynomial & Expected Majority Identity -/

/-- The three-worker multilinear majority polynomial $(q_1 + q_2 + q_3 - q_1 q_2 q_3) / 2$. -/
def majorityPoly3 (q₁ q₂ q₃ : ℝ) : ℝ :=
  (q₁ + q₂ + q₃ - q₁ * q₂ * q₃) / 2

theorem majorityPoly3_def (q₁ q₂ q₃ : ℝ) :
    majorityPoly3 q₁ q₂ q₃ = (q₁ + q₂ + q₃ - q₁ * q₂ * q₃) / 2 := by rfl

/-- The sum of any three signs in $\{-1, 1\}$ is nonzero, so three-worker majority voting has no
ties. -/
theorem add_three_signs_ne_zero {q₁ q₂ q₃ : ℝ}
    (hq₁ : q₁ = 1 ∨ q₁ = -1) (hq₂ : q₂ = 1 ∨ q₂ = -1) (hq₃ : q₃ = 1 ∨ q₃ = -1) :
    q₁ + q₂ + q₃ ≠ 0 := by
  rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl <;> rcases hq₃ with rfl | rfl <;>
    norm_num

/-- On $\{-1, 1\}^3$, the majority sign with threshold $0 \le q_1 + q_2 + q_3$ equals
`majorityPoly3 q₁ q₂ q₃`. -/
theorem majorityPoly3_eq_if_nonneg {q₁ q₂ q₃ : ℝ}
    (hq₁ : q₁ = 1 ∨ q₁ = -1) (hq₂ : q₂ = 1 ∨ q₂ = -1) (hq₃ : q₃ = 1 ∨ q₃ = -1) :
    (if 0 ≤ q₁ + q₂ + q₃ then (1 : ℝ) else -1) = majorityPoly3 q₁ q₂ q₃ := by
  rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl <;> rcases hq₃ with rfl | rfl <;>
    norm_num [majorityPoly3_def]

/-- On $\{-1, 1\}^3$, the majority sign with strict threshold $0 < q_1 + q_2 + q_3$ equals
`majorityPoly3 q₁ q₂ q₃`. -/
theorem majorityPoly3_eq_if_pos {q₁ q₂ q₃ : ℝ}
    (hq₁ : q₁ = 1 ∨ q₁ = -1) (hq₂ : q₂ = 1 ∨ q₂ = -1) (hq₃ : q₃ = 1 ∨ q₃ = -1) :
    (if 0 < q₁ + q₂ + q₃ then (1 : ℝ) else -1) = majorityPoly3 q₁ q₂ q₃ := by
  rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl <;> rcases hq₃ with rfl | rfl <;>
    norm_num [majorityPoly3_def]

theorem majorityPoly3_eq_one_or_neg_one {q₁ q₂ q₃ : ℝ}
    (hq₁ : q₁ = 1 ∨ q₁ = -1) (hq₂ : q₂ = 1 ∨ q₂ = -1) (hq₃ : q₃ = 1 ∨ q₃ = -1) :
    majorityPoly3 q₁ q₂ q₃ = 1 ∨ majorityPoly3 q₁ q₂ q₃ = -1 := by
  rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl <;> rcases hq₃ with rfl | rfl <;>
    norm_num [majorityPoly3_def]

theorem majorityPoly3_sq_eq_one {q₁ q₂ q₃ : ℝ}
    (hq₁ : q₁ = 1 ∨ q₁ = -1) (hq₂ : q₂ = 1 ∨ q₂ = -1) (hq₃ : q₃ = 1 ∨ q₃ = -1) :
    (majorityPoly3 q₁ q₂ q₃) ^ 2 = 1 := by
  rcases majorityPoly3_eq_one_or_neg_one hq₁ hq₂ hq₃ with h | h <;> rw [h] <;> norm_num

theorem abs_majorityPoly3_eq_one {q₁ q₂ q₃ : ℝ}
    (hq₁ : q₁ = 1 ∨ q₁ = -1) (hq₂ : q₂ = 1 ∨ q₂ = -1) (hq₃ : q₃ = 1 ∨ q₃ = -1) :
    |majorityPoly3 q₁ q₂ q₃| = 1 := by
  rcases majorityPoly3_eq_one_or_neg_one hq₁ hq₂ hq₃ with h | h <;> rw [h] <;> norm_num

@[simp, grind =]
theorem majorityPoly3_ssvrMvBoolSign_sq (b₁ b₂ b₃ : Bool) :
    (majorityPoly3 (ssvrMvBoolSign b₁) (ssvrMvBoolSign b₂) (ssvrMvBoolSign b₃)) ^ 2 = 1 :=
  majorityPoly3_sq_eq_one (ssvrMvBoolSign_eq_one_or_neg_one b₁)
    (ssvrMvBoolSign_eq_one_or_neg_one b₂) (ssvrMvBoolSign_eq_one_or_neg_one b₃)

@[simp, grind =]
theorem abs_majorityPoly3_ssvrMvBoolSign (b₁ b₂ b₃ : Bool) :
    |majorityPoly3 (ssvrMvBoolSign b₁) (ssvrMvBoolSign b₂) (ssvrMvBoolSign b₃)| = 1 :=
  abs_majorityPoly3_eq_one (ssvrMvBoolSign_eq_one_or_neg_one b₁)
    (ssvrMvBoolSign_eq_one_or_neg_one b₂) (ssvrMvBoolSign_eq_one_or_neg_one b₃)

/-- Expected majority vote identity: for three independent binary signs with normalized probability
mass functions `p₁, p₂, p₃`, the expected majority vote equals `majorityPoly3` evaluated at the
three individual sign means. -/
theorem sum_majorityPoly3_ssvrMvBoolSign {p₁ p₂ p₃ : Bool → ℝ}
    (hp₁ : ∑ b : Bool, p₁ b = 1) (hp₂ : ∑ b : Bool, p₂ b = 1) (hp₃ : ∑ b : Bool, p₃ b = 1) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      p₁ b₁ * p₂ b₂ * p₃ b₃ *
        majorityPoly3 (ssvrMvBoolSign b₁) (ssvrMvBoolSign b₂) (ssvrMvBoolSign b₃)) =
      majorityPoly3
        (∑ b : Bool, p₁ b * ssvrMvBoolSign b)
        (∑ b : Bool, p₂ b * ssvrMvBoolSign b)
        (∑ b : Bool, p₃ b * ssvrMvBoolSign b) := by
  rw [Fintype.sum_bool] at hp₁ hp₂ hp₃
  have h1 : p₁ false = 1 - p₁ true := by linarith
  have h2 : p₂ false = 1 - p₂ true := by linarith
  have h3 : p₃ false = 1 - p₃ true := by linarith
  simp only [Fintype.sum_bool, ssvrMvBoolSign_true, ssvrMvBoolSign_false, majorityPoly3_def,
    h1, h2, h3]
  ring

/-- The average of the sign-mean triple $(u, u, -2u)$ is zero. -/
theorem avg_zero_mean_triple (u : ℝ) : (u + u + (-2 * u)) / 3 = 0 := by ring

/-- Zero-mean cubic bias identity: evaluating `majorityPoly3` at $(u, u, -2u)$ yields $u^3$. -/
theorem majorityPoly3_zero_mean_triple (u : ℝ) : majorityPoly3 u u (-2 * u) = u ^ 3 := by
  simp only [majorityPoly3_def]; ring

theorem majorityPoly3_zero_mean_triple_pos {u : ℝ} (hu : 0 < u) :
    0 < majorityPoly3 u u (-2 * u) := by
  rw [majorityPoly3_zero_mean_triple]; positivity

/-! ### 4. Concrete Three-Worker One-Dimensional Counterexample Objectives -/

/-- Local objective $f_1(x) = f_2(x) = \frac{1}{2}\log\cosh x + \frac{1}{4}x$. -/
def majObj12 (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh x) + (1 / 4 : ℝ) * x

/-- Local objective $f_3(x) = \frac{1}{2}\log\cosh x - \frac{1}{2}x$. -/
def majObj3 (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh x) - (1 / 2 : ℝ) * x

/-- Global average objective $f(x) = \frac{1}{2}\log\cosh x$. -/
def majAvgObj (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh x)

/-- Derivative $f_1'(x) = f_2'(x) = \frac{1}{2}\tanh x + \frac{1}{4}$ of `majObj12`. -/
def majDeriv12 (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.tanh x + 1 / 4

/-- Derivative $f_3'(x) = \frac{1}{2}\tanh x - \frac{1}{2}$ of `majObj3`. -/
def majDeriv3 (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.tanh x - 1 / 2

/-- Derivative $h(x) = f'(x) = \frac{1}{2}\tanh x$ of `majAvgObj`. -/
def majAvgDeriv (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.tanh x

/-- Three-worker indexed family of local counterexample objectives: workers `0, 1` use `majObj12`
and worker `2` uses `majObj3`. -/
def majObj (j : Fin 3) (x : ℝ) : ℝ := if j = 2 then majObj3 x else majObj12 x

/-- Three-worker indexed family of local counterexample derivatives: workers `0, 1` use
`majDeriv12` and worker `2` uses `majDeriv3`. -/
def majObjDeriv (j : Fin 3) (x : ℝ) : ℝ := if j = 2 then majDeriv3 x else majDeriv12 x

theorem majObj12_def (x : ℝ) :
    majObj12 x = (1 / 2 : ℝ) * Real.log (Real.cosh x) + (1 / 4 : ℝ) * x := by rfl
theorem majObj3_def (x : ℝ) :
    majObj3 x = (1 / 2 : ℝ) * Real.log (Real.cosh x) - (1 / 2 : ℝ) * x := by rfl
theorem majAvgObj_def (x : ℝ) : majAvgObj x = (1 / 2 : ℝ) * Real.log (Real.cosh x) := by rfl
theorem majDeriv12_def (x : ℝ) : majDeriv12 x = (1 / 2 : ℝ) * Real.tanh x + 1 / 4 := by rfl
theorem majDeriv3_def (x : ℝ) : majDeriv3 x = (1 / 2 : ℝ) * Real.tanh x - 1 / 2 := by rfl
theorem majAvgDeriv_def (x : ℝ) : majAvgDeriv x = (1 / 2 : ℝ) * Real.tanh x := by rfl
theorem majObj_def (j : Fin 3) (x : ℝ) :
    majObj j x = if j = 2 then majObj3 x else majObj12 x := by rfl
theorem majObjDeriv_def (j : Fin 3) (x : ℝ) :
    majObjDeriv j x = if j = 2 then majDeriv3 x else majDeriv12 x := by rfl

@[simp, grind =] theorem majObj_zero (x : ℝ) : majObj 0 x = majObj12 x := by simp [majObj_def]
@[simp, grind =] theorem majObj_one (x : ℝ) : majObj 1 x = majObj12 x := by simp [majObj_def]
@[simp, grind =] theorem majObj_two (x : ℝ) : majObj 2 x = majObj3 x := by simp [majObj_def]
@[simp, grind =] theorem majObjDeriv_zero (x : ℝ) : majObjDeriv 0 x = majDeriv12 x := by
  simp [majObjDeriv_def]
@[simp, grind =] theorem majObjDeriv_one (x : ℝ) : majObjDeriv 1 x = majDeriv12 x := by
  simp [majObjDeriv_def]
@[simp, grind =] theorem majObjDeriv_two (x : ℝ) : majObjDeriv 2 x = majDeriv3 x := by
  simp [majObjDeriv_def]

theorem majAvgObj_eq_avg (x : ℝ) : (majObj12 x + majObj12 x + majObj3 x) / 3 = majAvgObj x := by
  simp only [majObj12_def, majObj3_def, majAvgObj_def]; ring

theorem majAvgObj_eq_fin3_avg (x : ℝ) : (3 : ℝ)⁻¹ * ∑ j : Fin 3, majObj j x = majAvgObj x := by
  rw [Fin.sum_univ_three]
  simp only [majObj_zero, majObj_one, majObj_two, majObj12_def, majObj3_def, majAvgObj_def]; ring

theorem majAvgDeriv_eq_avg (x : ℝ) :
    (majDeriv12 x + majDeriv12 x + majDeriv3 x) / 3 = majAvgDeriv x := by
  simp only [majDeriv12_def, majDeriv3_def, majAvgDeriv_def]; ring

theorem majAvgDeriv_eq_fin3_avg (x : ℝ) :
    (3 : ℝ)⁻¹ * ∑ j : Fin 3, majObjDeriv j x = majAvgDeriv x := by
  rw [Fin.sum_univ_three]
  simp only [majObjDeriv_zero, majObjDeriv_one, majObjDeriv_two, majDeriv12_def, majDeriv3_def,
    majAvgDeriv_def]; ring

/-- Lower bound $\cosh x \ge e^{|x|} / 2$ for all $x \in \mathbb{R}$. -/
theorem exp_abs_div_two_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_neg hx]; linarith [Real.exp_pos x]

private lemma one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

/-- Lower bound $\log\cosh x \ge |x| - \log 2$ for all $x \in \mathbb{R}$. -/
theorem abs_sub_log_two_le_log_cosh (x : ℝ) : |x| - Real.log 2 ≤ Real.log (Real.cosh x) := by
  have hlog : |x| - Real.log 2 = Real.log (Real.exp |x| / 2) := by
    rw [Real.log_div (Real.exp_pos |x|).ne' (by norm_num), Real.log_exp]
  rw [hlog]
  exact Real.log_le_log (by positivity) (exp_abs_div_two_le_cosh x)

/-- Lower bound $f_1(x) = f_2(x) \ge -\frac{1}{2}\log 2$. -/
theorem neg_log_two_div_two_le_majObj12 (x : ℝ) : -(Real.log 2 / 2) ≤ majObj12 x := by
  rw [majObj12_def]; linarith [abs_sub_log_two_le_log_cosh x, neg_le_abs x, abs_nonneg x]

/-- Lower bound $f_3(x) \ge -\frac{1}{2}\log 2$. -/
theorem neg_log_two_div_two_le_majObj3 (x : ℝ) : -(Real.log 2 / 2) ≤ majObj3 x := by
  rw [majObj3_def]; linarith [abs_sub_log_two_le_log_cosh x, le_abs_self x]

/-- Uniform lower bound $-\frac{1}{2}\log 2 \le f_j(x)$ for every worker $j \in \mathrm{Fin}\,3$. -/
theorem neg_log_two_div_two_le_majObj (j : Fin 3) (x : ℝ) : -(Real.log 2 / 2) ≤ majObj j x := by
  rw [majObj_def]; split_ifs
  · exact neg_log_two_div_two_le_majObj3 x
  · exact neg_log_two_div_two_le_majObj12 x

theorem majAvgObj_nonneg (x : ℝ) : 0 ≤ majAvgObj x := by
  rw [majAvgObj_def]; linarith [Real.log_nonneg (one_le_cosh x)]

@[simp, grind =] theorem majAvgObj_zero : majAvgObj 0 = 0 := by simp [majAvgObj_def]

/-- The point $x = 0$ is a global minimizer of `majAvgObj`. -/
theorem isMinOn_majAvgObj_zero : IsMinOn majAvgObj Set.univ 0 := by
  intro x _; rw [majAvgObj_zero]; exact majAvgObj_nonneg x

theorem hasDerivAt_log_cosh (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (Real.cosh y)) (Real.tanh x) x := by
  have h := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at h

theorem hasDerivAt_majAvgObj (x : ℝ) : HasDerivAt majAvgObj (majAvgDeriv x) x :=
  (hasDerivAt_log_cosh x).const_mul (1 / 2 : ℝ)

theorem hasDerivAt_majObj12 (x : ℝ) : HasDerivAt majObj12 (majDeriv12 x) x :=
  ((hasDerivAt_log_cosh x).const_mul (1 / 2 : ℝ)).add
    (by simpa using (hasDerivAt_id x).const_mul (1 / 4 : ℝ))

theorem hasDerivAt_majObj3 (x : ℝ) : HasDerivAt majObj3 (majDeriv3 x) x :=
  ((hasDerivAt_log_cosh x).const_mul (1 / 2 : ℝ)).sub
    (by simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ))

/-- Derivative of `majObj j` is `majObjDeriv j` for every worker $j \in \mathrm{Fin}\,3$. -/
theorem hasDerivAt_majObj (j : Fin 3) (x : ℝ) : HasDerivAt (majObj j) (majObjDeriv j x) x := by
  by_cases hj : j = 2
  · have hf : majObj j = majObj3 := funext fun y ↦ by simp [majObj_def, hj]
    have hd : majObjDeriv j x = majDeriv3 x := by simp [majObjDeriv_def, hj]
    rw [hf, hd]; exact hasDerivAt_majObj3 x
  · have hf : majObj j = majObj12 := funext fun y ↦ by simp [majObj_def, hj]
    have hd : majObjDeriv j x = majDeriv12 x := by simp [majObjDeriv_def, hj]
    rw [hf, hd]; exact hasDerivAt_majObj12 x

theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x), abs_le, Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

theorem abs_majDeriv12_le_one (x : ℝ) : |majDeriv12 x| ≤ 1 := by
  rw [majDeriv12_def, abs_le]; constructor <;> linarith [abs_le.mp (abs_tanh_le_one x)]

theorem abs_majDeriv3_le_one (x : ℝ) : |majDeriv3 x| ≤ 1 := by
  rw [majDeriv3_def, abs_le]; constructor <;> linarith [abs_le.mp (abs_tanh_le_one x)]

/-- Uniform gradient bound $|f_j'(x)| \le 1$ for every worker $j \in \mathrm{Fin}\,3$. -/
theorem abs_majObjDeriv_le_one (j : Fin 3) (x : ℝ) : |majObjDeriv j x| ≤ 1 := by
  rw [majObjDeriv_def]; split_ifs
  · exact abs_majDeriv3_le_one x
  · exact abs_majDeriv12_le_one x

theorem abs_majAvgDeriv_le_half (x : ℝ) : |majAvgDeriv x| ≤ 1 / 2 := by
  rw [majAvgDeriv_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [abs_tanh_le_one x]

@[simp, grind =] theorem majAvgDeriv_zero : majAvgDeriv 0 = 0 := by simp [majAvgDeriv_def]

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have h : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq x, sq (Real.cosh x), sq (Real.sinh x)]
  rwa [hnum, one_div] at hd

theorem hasDerivAt_majAvgDeriv (x : ℝ) :
    HasDerivAt majAvgDeriv ((1 / 2 : ℝ) * ((Real.cosh x) ^ 2)⁻¹) x :=
  (hasDerivAt_tanh x).const_mul (1 / 2 : ℝ)

theorem hasDerivAt_majDeriv12 (x : ℝ) :
    HasDerivAt majDeriv12 ((1 / 2 : ℝ) * ((Real.cosh x) ^ 2)⁻¹) x :=
  ((hasDerivAt_tanh x).const_mul (1 / 2 : ℝ)).add_const (1 / 4 : ℝ)

theorem hasDerivAt_majDeriv3 (x : ℝ) :
    HasDerivAt majDeriv3 ((1 / 2 : ℝ) * ((Real.cosh x) ^ 2)⁻¹) x :=
  ((hasDerivAt_tanh x).const_mul (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)

/-- Second derivative $f_j''(x) = 1 / (2 \cosh^2 x)$ for every worker $j \in \mathrm{Fin}\,3$. -/
theorem hasDerivAt_majObjDeriv (j : Fin 3) (x : ℝ) :
    HasDerivAt (majObjDeriv j) ((1 / 2 : ℝ) * ((Real.cosh x) ^ 2)⁻¹) x := by
  by_cases hj : j = 2
  · have hf : majObjDeriv j = majDeriv3 := funext fun y ↦ by simp [majObjDeriv_def, hj]
    rw [hf]; exact hasDerivAt_majDeriv3 x
  · have hf : majObjDeriv j = majDeriv12 := funext fun y ↦ by simp [majObjDeriv_def, hj]
    rw [hf]; exact hasDerivAt_majDeriv12 x

/-- The second derivative $1 / (2 \cosh^2 x)$ lies in $(0, 1/2]$. -/
theorem majSecondDeriv_bounds (x : ℝ) :
    0 < (1 / 2 : ℝ) * ((Real.cosh x) ^ 2)⁻¹ ∧ (1 / 2 : ℝ) * ((Real.cosh x) ^ 2)⁻¹ ≤ 1 / 2 := by
  have hsq : 1 ≤ (Real.cosh x) ^ 2 := by nlinarith [one_le_cosh x]
  exact ⟨by positivity, by linarith [inv_le_one_of_one_le₀ hsq]⟩

theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖((Real.cosh z) ^ 2)⁻¹‖ ≤ (1 : ℝ) := by
    intro z _
    have hsq : 1 ≤ (Real.cosh z) ^ 2 := by nlinarith [one_le_cosh z]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hsq
  have hderiv : ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt Real.tanh ((Real.cosh z) ^ 2)⁻¹ Set.univ z :=
    fun z _ ↦ (hasDerivAt_tanh z).hasDerivWithinAt
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound convex_univ (Set.mem_univ y) (Set.mem_univ x)

theorem abs_majAvgDeriv_sub_le (x y : ℝ) :
    |majAvgDeriv x - majAvgDeriv y| ≤ (1 / 2 : ℝ) * |x - y| := by
  have h : majAvgDeriv x - majAvgDeriv y = (1 / 2 : ℝ) * (Real.tanh x - Real.tanh y) := by
    simp only [majAvgDeriv_def]; ring
  rw [h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left (abs_tanh_sub_le x y) (by norm_num)

theorem abs_majDeriv12_sub_le (x y : ℝ) :
    |majDeriv12 x - majDeriv12 y| ≤ (1 / 2 : ℝ) * |x - y| := by
  have h : majDeriv12 x - majDeriv12 y = majAvgDeriv x - majAvgDeriv y := by
    simp only [majDeriv12_def, majAvgDeriv_def]; ring
  rw [h]; exact abs_majAvgDeriv_sub_le x y

theorem abs_majDeriv3_sub_le (x y : ℝ) :
    |majDeriv3 x - majDeriv3 y| ≤ (1 / 2 : ℝ) * |x - y| := by
  have h : majDeriv3 x - majDeriv3 y = majAvgDeriv x - majAvgDeriv y := by
    simp only [majDeriv3_def, majAvgDeriv_def]; ring
  rw [h]; exact abs_majAvgDeriv_sub_le x y

/-- $1/2$-smoothness of every local objective `majObj j` for $j \in \mathrm{Fin}\,3$. -/
theorem abs_majObjDeriv_sub_le (j : Fin 3) (x y : ℝ) :
    |majObjDeriv j x - majObjDeriv j y| ≤ (1 / 2 : ℝ) * |x - y| := by
  rw [majObjDeriv_def, majObjDeriv_def]; split_ifs
  · exact abs_majDeriv3_sub_le x y
  · exact abs_majDeriv12_sub_le x y

/-! ### 5. Conditional Expected Vote $M(x)$, Slope Bound, and Drift Inequality -/

/-- The conditional expected majority vote $M(x) = \mathbb{E}[s_t \mid x_t = x]$ for radius
$R = 4$ on the three-worker counterexample objectives. -/
def majExpectedVote (x : ℝ) : ℝ :=
  majorityPoly3 (majDeriv12 x / 4) (majDeriv12 x / 4) (majDeriv3 x / 4)

theorem majExpectedVote_def (x : ℝ) :
    majExpectedVote x =
      majorityPoly3 (majDeriv12 x / 4) (majDeriv12 x / 4) (majDeriv3 x / 4) := by rfl

theorem majDeriv12_div_four (x : ℝ) : majDeriv12 x / 4 = majAvgDeriv x / 4 + 1 / 16 := by
  simp only [majDeriv12_def, majAvgDeriv_def]; ring

theorem majDeriv3_div_four (x : ℝ) : majDeriv3 x / 4 = majAvgDeriv x / 4 - 2 * (1 / 16 : ℝ) := by
  simp only [majDeriv3_def, majAvgDeriv_def]; ring

theorem majSignProduct_expand (z u : ℝ) :
    (z + u) ^ 2 * (z - 2 * u) = z ^ 3 - 3 * u ^ 2 * z - 2 * u ^ 3 := by ring

/-- Explicit polynomial representation of $M(x)$ in terms of $z = h(x)/4$ and $u = 1/16$:
$M(x) = \frac{3(1 + u^2)z - z^3 + 2 u^3}{2}$. -/
theorem majExpectedVote_eq_poly (x : ℝ) :
    majExpectedVote x =
      (3 * (1 + (1 / 16 : ℝ) ^ 2) * (majAvgDeriv x / 4) -
        (majAvgDeriv x / 4) ^ 3 + 2 * (1 / 16 : ℝ) ^ 3) / 2 := by
  rw [majExpectedVote_def, majDeriv12_div_four, majDeriv3_div_four, majorityPoly3_def]; ring

theorem majExpectedVote_zero : majExpectedVote 0 = (1 / 16 : ℝ) ^ 3 := by
  rw [majExpectedVote_eq_poly, majAvgDeriv_zero]; ring

@[simp, grind =]
theorem majExpectedVote_zero_eq : majExpectedVote 0 = 1 / 4096 := by
  rw [majExpectedVote_zero]; norm_num

/-- `majExpectedVote x` equals the exact expectation of the majority vote over three independent
Boolean sign draws with probabilities `ssvrMvSignProb 4` at `x`. -/
theorem majExpectedVote_eq_sum_signProb (x : ℝ) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      ssvrMvSignProb 4 (majDeriv12 x) b₁ *
        ssvrMvSignProb 4 (majDeriv12 x) b₂ *
        ssvrMvSignProb 4 (majDeriv3 x) b₃ *
        majorityPoly3 (ssvrMvBoolSign b₁) (ssvrMvBoolSign b₂) (ssvrMvBoolSign b₃)) =
      majExpectedVote x := by
  rw [sum_majorityPoly3_ssvrMvBoolSign
    (sum_ssvrMvSignProb 4 (majDeriv12 x))
    (sum_ssvrMvSignProb 4 (majDeriv12 x))
    (sum_ssvrMvSignProb 4 (majDeriv3 x))]
  rw [sum_ssvrMvSignProb_mul_ssvrMvBoolSign, sum_ssvrMvSignProb_mul_ssvrMvBoolSign,
    majExpectedVote_def]

/-- `Fin 3 → Bool` product-distribution form linking `ssvrMvSignProb 4 (majObjDeriv j x)` to
`majExpectedVote x`. -/
theorem majExpectedVote_eq_sum_fin3 (x : ℝ) :
    (∑ q : Fin 3 → Bool,
      (∏ j : Fin 3, ssvrMvSignProb 4 (majObjDeriv j x) (q j)) *
        majorityPoly3 (ssvrMvBoolSign (q 0)) (ssvrMvBoolSign (q 1)) (ssvrMvBoolSign (q 2))) =
      majExpectedVote x := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun q ↦ (q 0, q 1, q 2)
      invFun := fun p j ↦ if j = 0 then p.1 else if j = 1 then p.2.1 else p.2.2
      left_inv := fun q ↦ by funext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦
    ssvrMvSignProb 4 (majDeriv12 x) p.1 * ssvrMvSignProb 4 (majDeriv12 x) p.2.1 *
      ssvrMvSignProb 4 (majDeriv3 x) p.2.2 *
      majorityPoly3 (ssvrMvBoolSign p.1) (ssvrMvBoolSign p.2.1) (ssvrMvBoolSign p.2.2))]
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    exact majExpectedVote_eq_sum_signProb x
  · intro q; rw [Fin.prod_univ_three]; simp [e]

/-- Slope $dM/dh = \frac{3}{8}(1 + u^2 - z^2)$ with $u = 1/16$. -/
def majSlope (z : ℝ) : ℝ :=
  (3 / 8 : ℝ) * (1 + (1 / 16 : ℝ) ^ 2 - z ^ 2)

theorem majSlope_def (z : ℝ) :
    majSlope z = (3 / 8 : ℝ) * (1 + (1 / 16 : ℝ) ^ 2 - z ^ 2) := by rfl

/-- Derivative of the polynomial $h \mapsto M(h)$ equals `majSlope (h / 4)`. -/
theorem hasDerivAt_majExpectedVote_of_h (h : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (3 * (1 + (1 / 16 : ℝ) ^ 2) * (t / 4) -
        (t / 4) ^ 3 + 2 * (1 / 16 : ℝ) ^ 3) / 2)
      (majSlope (h / 4)) h := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4 : ℝ) h := by
    simpa using (hasDerivAt_id h).div_const (4 : ℝ)
  have hd2 := (hd1.const_mul (3 * (1 + (1 / 16 : ℝ) ^ 2))).sub (hd1.pow 3)
  have hd3 := (hd2.add_const (2 * (1 / 16 : ℝ) ^ 3)).div_const (2 : ℝ)
  refine hd3.congr_deriv ?_; rw [majSlope_def]; ring

/-- Slope bounds $0 < dM/dh \le 771 / 2048$ for $|z| \le 1/8$. -/
theorem majSlope_bounds {z : ℝ} (hz : |z| ≤ 1 / 8) :
    0 < majSlope z ∧ majSlope z ≤ 771 / 2048 := by
  rw [majSlope_def]
  have hz2 : z ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h1 := (abs_le.mp hz).1; have h2 := (abs_le.mp hz).2; nlinarith
  have hz0 : 0 ≤ z ^ 2 := sq_nonneg z
  constructor <;> linarith

theorem abs_majAvgDeriv_div_four_le (x : ℝ) : |majAvgDeriv x / 4| ≤ 1 / 8 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [abs_majAvgDeriv_le_half x]

/-- Lipschitz bound $|M(x) - 1/4096| \le (771 / 2048) |h(x)|$. -/
theorem abs_majExpectedVote_sub_zero_le (x : ℝ) :
    |majExpectedVote x - 1 / 4096| ≤ (771 / 2048 : ℝ) * |majAvgDeriv x| := by
  have hfactor : majExpectedVote x - 1 / 4096 =
      majAvgDeriv x * ((3 / 8 : ℝ) * (1 + (1 / 16 : ℝ) ^ 2) - (majAvgDeriv x) ^ 2 / 128) := by
    rw [majExpectedVote_eq_poly]; ring
  have hsq_nonneg : 0 ≤ (majAvgDeriv x) ^ 2 := sq_nonneg (majAvgDeriv x)
  have hsq_le : (majAvgDeriv x) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h := abs_le.mp (abs_majAvgDeriv_le_half x); nlinarith
  have hsec_pos : 0 ≤ (3 / 8 : ℝ) * (1 + (1 / 16 : ℝ) ^ 2) - (majAvgDeriv x) ^ 2 / 128 := by
    linarith
  have hsec_le :
      (3 / 8 : ℝ) * (1 + (1 / 16 : ℝ) ^ 2) - (majAvgDeriv x) ^ 2 / 128 ≤ 771 / 2048 := by
    linarith
  rw [hfactor, abs_mul, abs_of_nonneg hsec_pos]
  nlinarith [abs_nonneg (majAvgDeriv x)]

theorem abs_zero_sub_majExpectedVote_le (x : ℝ) :
    |1 / 4096 - majExpectedVote x| ≤ (771 / 2048 : ℝ) * |majAvgDeriv x| := by
  rw [abs_sub_comm]; exact abs_majExpectedVote_sub_zero_le x

theorem half_lt_tanh_one : (1 / 2 : ℝ) < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_le : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hinv_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), lt_div_iff₀ (by linarith)]
  linarith

theorem tanh_monotone : Monotone Real.tanh := by
  apply monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_tanh x).differentiableAt)
  intro x; rw [(hasDerivAt_tanh x).deriv]; positivity

theorem one_div_sixteen_le_majAvgDeriv_div_four {x : ℝ} (hx : 1 ≤ x) :
    1 / 16 ≤ majAvgDeriv x / 4 := by
  rw [majAvgDeriv_def]; have h1 : Real.tanh 1 ≤ Real.tanh x := tanh_monotone hx
  linarith [half_lt_tanh_one]

theorem majAvgDeriv_div_four_le_neg_one_div_sixteen {x : ℝ} (hx : x ≤ -1) :
    majAvgDeriv x / 4 ≤ -1 / 16 := by
  rw [majAvgDeriv_def]; have h1 : Real.tanh x ≤ Real.tanh (-1) := tanh_monotone hx
  rw [Real.tanh_neg] at h1; linarith [half_lt_tanh_one]

private lemma majExpectedVote_factored (x : ℝ) :
    majExpectedVote x = ((majAvgDeriv x / 4) *
      (3 * (1 + (1 / 16 : ℝ) ^ 2) - (majAvgDeriv x / 4) ^ 2) + 2 * (1 / 16 : ℝ) ^ 3) / 2 := by
  rw [majExpectedVote_eq_poly]; ring

theorem majExpectedVote_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < majExpectedVote x := by
  rw [majExpectedVote_factored]; set z := majAvgDeriv x / 4
  have hz_low : 1 / 16 ≤ z := one_div_sixteen_le_majAvgDeriv_div_four hx
  have hz_high : z ≤ 1 / 8 := (abs_le.mp (abs_majAvgDeriv_div_four_le x)).2
  have hz2 : z ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
  nlinarith

theorem majExpectedVote_neg_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : majExpectedVote x < 0 := by
  rw [majExpectedVote_factored]; set z := majAvgDeriv x / 4
  have hz_high : z ≤ -1 / 16 := majAvgDeriv_div_four_le_neg_one_div_sixteen hx
  have hz_low : -(1 / 8 : ℝ) ≤ z := (abs_le.mp (abs_majAvgDeriv_div_four_le x)).1
  have hz2 : z ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
  nlinarith

theorem mul_majExpectedVote_nonneg_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    0 ≤ x * majExpectedVote x := by
  rcases le_abs.mp hx with hx1 | hx2
  · exact mul_nonneg (by linarith) (majExpectedVote_pos_of_one_le hx1).le
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (majExpectedVote_neg_of_le_neg_one (by linarith)).le

theorem abs_majExpectedVote_le_one (x : ℝ) : |majExpectedVote x| ≤ 1 := by
  rw [majExpectedVote_factored, abs_le]; set z := majAvgDeriv x / 4
  have hz1 : -(1 / 8 : ℝ) ≤ z := (abs_le.mp (abs_majAvgDeriv_div_four_le x)).1
  have hz2 : z ≤ 1 / 8 := (abs_le.mp (abs_majAvgDeriv_div_four_le x)).2
  have hz_sq : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := ⟨sq_nonneg z, by nlinarith⟩
  constructor <;> nlinarith

/-- Unbounded-iterate drift lower bound $x M(x) \ge -1$ for every $x \in \mathbb{R}$. -/
theorem neg_one_le_mul_majExpectedVote (x : ℝ) : -1 ≤ x * majExpectedVote x := by
  rcases le_or_gt 1 |x| with hx | hx
  · linarith [mul_majExpectedVote_nonneg_of_one_le_abs hx]
  · have habs : |x * majExpectedVote x| ≤ 1 := by
      rw [abs_mul]; have hM := abs_majExpectedVote_le_one x
      nlinarith [abs_nonneg x, abs_nonneg (majExpectedVote x)]
    exact (abs_le.mp habs).1

end Papers.arxiv_2609_18656

end
