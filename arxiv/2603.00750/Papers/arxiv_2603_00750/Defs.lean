module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Pruss, "A simple integral
   representation of single-event scoring rules", arXiv:2603.00750 (v1),
   https://arxiv.org/abs/2603.00750. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Proper Single-Event Scoring Rules: Definitions, Duality, and Uniqueness

This module formalizes the foundational definitions and structural properties of single-event
proper scoring rules from Alexander R. Pruss, "A simple integral representation of single-event
scoring rules" (`arXiv:2603.00750v1`), under standard Lean axioms.

A single-event scoring rule is modeled as a pair `T F : unitInterval → EReal` with values in
`[-\infty, \infty)` (`≠ ⊤`), finite on `(0, 1)`, satisfying
$p T(q) + (1 - p) F(q) \le p T(p) + (1 - p) F(p)$ for all $p, q \in [0, 1]$ under
$0 \cdot (-\infty) = 0$.

## Main declarations

* `Papers.arxiv_2603_00750.expectedScore`, `Papers.arxiv_2603_00750.IsProperScoringRule`:
  expected score $p T(q) + (1 - p) F(q)$ and proper single-event scoring rule predicate.
* `Papers.arxiv_2603_00750.IsProperScoringRule.first_one_ne_bot`,
  `Papers.arxiv_2603_00750.IsProperScoringRule.second_zero_ne_bot`: finiteness of $T(1)$ and
  $F(0)$.
* `Papers.arxiv_2603_00750.IsProperScoringRule.div_one_sub_mul_sub_toReal_le`,
  `Papers.arxiv_2603_00750.IsProperScoringRule.sub_toReal_le_div_one_sub_mul_sub_toReal`:
  two-sided interior increment bounds relating $F$ and $T$.
* `Papers.arxiv_2603_00750.dualRule`,
  `Papers.arxiv_2603_00750.isProperScoringRule_dualRule_iff`: reflection duality
  $g^*(x) = g(1 - x)$ exchanging $(T, F)$ and $(F^*, T^*)$.
* `Papers.arxiv_2603_00750.IsProperScoringRule.monotone_first`,
  `Papers.arxiv_2603_00750.IsProperScoringRule.antitone_second`: Schervish monotonicity of $T$
  and antitonicity of $F$ on `[0, 1]`.
* `Papers.arxiv_2603_00750.IsProperScoringRule.continuousAt_second_zero_of_first_zero_ne_bot`,
  `Papers.arxiv_2603_00750.IsProperScoringRule.second_one_eq_bot_of_not_continuousAt_first_one`,
  `Papers.arxiv_2603_00750.IsProperScoringRule.continuousAt_first_one_of_second_one_ne_bot`,
  `Papers.arxiv_2603_00750.IsProperScoringRule.first_zero_eq_bot_of_not_continuousAt_second_zero`:
  boundary continuity and $-\infty$-forcing laws at $0$ and $1$.
* `Papers.arxiv_2603_00750.sub_eq_const_on_Ioo_of_isProperScoringRule`,
  `Papers.arxiv_2603_00750.sub_eq_const_on_Ico_of_first_zero_ne_bot`,
  `Papers.arxiv_2603_00750.sub_eq_const_on_Ico_of_continuousAt_zero`: uniqueness of the second
  component up to a real constant on `(0, 1)` and on `[0, 1)`.
* `Papers.arxiv_2603_00750.exists_const_and_jump_at_zero_of_continuousAt_zero`,
  `Papers.arxiv_2603_00750.exists_isProperScoringRule_not_const_diff_on_Ico`: boundary jump
  relation at $0$ and counterexample on `[0, 1)` when $T(0) = -\infty$.

## Source correspondence

* Opening definitions and Schervish monotonicity (`representation.tex`, lines 143–149):
  `expectedScore`, `IsProperScoringRule`, `IsProperScoringRule.monotone_first`,
  `IsProperScoringRule.antitone_second`.
* Reflection duality (`representation.tex`, lines 179–180): `dualRule`,
  `isProperScoringRule_dualRule_iff`.
* Uniqueness up to a constant (`\label{lem:unique}`, `representation.tex`, lines 209–263):
  `sub_eq_const_on_Ioo_of_isProperScoringRule`, `sub_eq_const_on_Ico_of_first_zero_ne_bot`,
  `sub_eq_const_on_Ico_of_continuousAt_zero`.
* Boundary discontinuity and jump analysis (`representation.tex`, lines 355–370):
  `IsProperScoringRule.second_one_eq_bot_of_not_continuousAt_first_one`,
  `IsProperScoringRule.le_add_const_at_one_of_continuousAt_one`.

## Formalization Notes

* In `representation.tex` (line 143, `arXiv:2603.00750v1`), the opening sentence writes the
  codomain of $(T, F)$ as $[-\infty, 0)$, whereas `\label{thm:repr}` (line 167), `\label{cor:F}`
  (line 183), the corollaries (lines 196–205), and the proof (lines 266–283) use functions into
  $[-\infty, \infty)$. Following the body of the paper, `IsProperScoringRule` requires
  $T(x) \neq \top$ and $F(x) \neq \top$.
* In `\label{lem:unique}` (`representation.tex`, lines 209–211, `arXiv:2603.00750v1`), $F$ and $K$
  are stated to differ by a constant on $[0, 1)$ whenever $(T, F)$ and $(T, K)$ are proper. When
  $T(0) = -\infty$, $K(0)$ may exceed $\lim_{x \to 0^+} K(x)$ by any $c_0 \ge 0$ without affecting
  propriety (`exists_isProperScoringRule_not_const_diff_on_Ico`). Constant difference holds
  unconditionally on $(0, 1)$ (`sub_eq_const_on_Ioo_of_isProperScoringRule`) and on $[0, 1)$ when
  $T(0) \neq -\infty$ (`sub_eq_const_on_Ico_of_first_zero_ne_bot`) or when $F, K$ are continuous
  at $0$ (`sub_eq_const_on_Ico_of_continuousAt_zero`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2603_00750

/-! ### Private unit-interval helpers -/

private def midpointUnit : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private lemma midpointUnit_pos : (0 : unitInterval) < midpointUnit := by
  change (0 : ℝ) < 1 / 2; norm_num
private lemma midpointUnit_lt_one : midpointUnit < (1 : unitInterval) := by
  change (1 / 2 : ℝ) < 1; norm_num

private def rightApproachSeq (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 2), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma rightApproachSeq_pos (n : ℕ) : (0 : unitInterval) < rightApproachSeq n := by
  change (0 : ℝ) < 1 / ((n : ℝ) + 2); positivity

private lemma rightApproachSeq_lt_one (n : ℕ) : rightApproachSeq n < (1 : unitInterval) := by
  change 1 / ((n : ℝ) + 2) < (1 : ℝ)
  rw [div_lt_one (by positivity)]; linarith

private lemma tendsto_rightApproachSeq :
    Tendsto rightApproachSeq atTop (𝓝 (0 : unitInterval)) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_subtype_rng.mpr ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)

/-! ### Expected score and proper single-event scoring rules -/

/-- Expected extended-real score $p T(q) + (1 - p) F(q)$ of reporting probability $q \in [0, 1]$
under true event probability $p \in [0, 1]$, using the convention $0 \cdot (-\infty) = 0$ built
into `EReal` multiplication. -/
def expectedScore (T F : unitInterval → EReal) (p q : unitInterval) : EReal :=
  ((p : ℝ) : EReal) * T q + ((1 - (p : ℝ) : ℝ) : EReal) * F q

theorem expectedScore_def (T F : unitInterval → EReal) (p q : unitInterval) :
    expectedScore T F p q = ((p : ℝ) : EReal) * T q + ((1 - (p : ℝ) : ℝ) : EReal) * F q := by rfl

@[simp, grind =]
theorem expectedScore_zero_left (T F : unitInterval → EReal) (q : unitInterval) :
    expectedScore T F 0 q = F q := by simp [expectedScore_def]

@[simp, grind =]
theorem expectedScore_one_left (T F : unitInterval → EReal) (q : unitInterval) :
    expectedScore T F 1 q = T q := by simp [expectedScore_def]

/-- When $T(q) = t$ and $F(q) = f$ are finite real values, `expectedScore T F p q` equals the real
expected score $p t + (1 - p) f$ coerced to `EReal`. -/
theorem expectedScore_coe {T F : unitInterval → EReal} {p q : unitInterval} {t f : ℝ}
    (ht : T q = (t : EReal)) (hf : F q = (f : EReal)) :
    expectedScore T F p q = (((p : ℝ) * t + (1 - (p : ℝ)) * f : ℝ) : EReal) := by
  rw [expectedScore_def, ht, hf]; norm_cast

/-- Expresses `expectedScore T F p q` in terms of `EReal.toReal` whenever $T(q)$ and $F(q)$ are
both finite. -/
theorem expectedScore_eq_coe_toReal {T F : unitInterval → EReal} (p : unitInterval)
    {q : unitInterval} (hTq_top : T q ≠ ⊤) (hTq_bot : T q ≠ ⊥)
    (hFq_top : F q ≠ ⊤) (hFq_bot : F q ≠ ⊥) :
    expectedScore T F p q =
      (((p : ℝ) * (T q).toReal + (1 - (p : ℝ)) * (F q).toReal : ℝ) : EReal) := by
  exact expectedScore_coe (EReal.coe_toReal hTq_top hTq_bot).symm
    (EReal.coe_toReal hFq_top hFq_bot).symm

/-- Shifting the first component $T$ by a real constant $C$ shifts `expectedScore` by $p C$. -/
theorem expectedScore_add_const_left (T F : unitInterval → EReal) (C : ℝ) (p q : unitInterval) :
    expectedScore (fun x ↦ T x + (C : EReal)) F p q =
      expectedScore T F p q + (((p : ℝ) * C : ℝ) : EReal) := by
  have hp0 : (0 : EReal) ≤ ((p : ℝ) : EReal) := EReal.coe_nonneg.mpr p.2.1
  rw [expectedScore_def, expectedScore_def,
    EReal.left_distrib_of_nonneg_of_ne_top hp0 (EReal.coe_ne_top _), ← EReal.coe_mul]
  ac_rfl

/-- Shifting the second component $F$ by a real constant $C$ shifts `expectedScore` by
$(1 - p) C$. -/
theorem expectedScore_add_const_right (T F : unitInterval → EReal) (C : ℝ) (p q : unitInterval) :
    expectedScore T (fun x ↦ F x + (C : EReal)) p q =
      expectedScore T F p q + (((1 - (p : ℝ)) * C : ℝ) : EReal) := by
  have hp1 : (0 : EReal) ≤ ((1 - (p : ℝ) : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (unitInterval.one_sub_nonneg p)
  rw [expectedScore_def, expectedScore_def,
    EReal.left_distrib_of_nonneg_of_ne_top hp1 (EReal.coe_ne_top _), ← EReal.coe_mul, add_assoc]

/-- Shifting both components $(T, F)$ by the same real constant $C$ shifts `expectedScore` by
$C$. -/
theorem expectedScore_add_const (T F : unitInterval → EReal) (C : ℝ) (p q : unitInterval) :
    expectedScore (fun x ↦ T x + (C : EReal)) (fun x ↦ F x + (C : EReal)) p q =
      expectedScore T F p q + (C : EReal) := by
  rw [expectedScore_add_const_left, expectedScore_add_const_right, add_assoc, ← EReal.coe_add]
  congr 2; ring

/-- A pair of functions $T, F : [0, 1] \to [-\infty, \infty]$ is a proper single-event scoring rule
if neither takes the value $+\infty$, both are finite (not $-\infty$) on $(0, 1)$, and reporting
the true probability $q = p$ maximizes the expected score $p T(q) + (1 - p) F(q)$ for all
$p, q \in [0, 1]$. -/
def IsProperScoringRule (T F : unitInterval → EReal) : Prop :=
  (∀ x, T x ≠ ⊤) ∧ (∀ x, F x ≠ ⊤) ∧
    (∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥ ∧ F x ≠ ⊥) ∧
    ∀ p q : unitInterval, expectedScore T F p q ≤ expectedScore T F p p

theorem isProperScoringRule_def (T F : unitInterval → EReal) :
    IsProperScoringRule T F =
      ((∀ x, T x ≠ ⊤) ∧ (∀ x, F x ≠ ⊤) ∧
        (∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥ ∧ F x ≠ ⊥) ∧
        ∀ p q : unitInterval, expectedScore T F p q ≤ expectedScore T F p p) := by rfl

@[simp, grind =]
theorem isProperScoringRule_iff {T F : unitInterval → EReal} :
    IsProperScoringRule T F ↔
      (∀ x, T x ≠ ⊤) ∧ (∀ x, F x ≠ ⊤) ∧
        (∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥ ∧ F x ≠ ⊥) ∧
        ∀ p q : unitInterval, expectedScore T F p q ≤ expectedScore T F p p := by rfl

/-- The first component $T$ of a proper scoring rule never takes the value $+\infty$. -/
theorem IsProperScoringRule.first_ne_top {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (x : unitInterval) : T x ≠ ⊤ := by exact h.1 x
/-- The second component $F$ of a proper scoring rule never takes the value $+\infty$. -/
theorem IsProperScoringRule.second_ne_top {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (x : unitInterval) : F x ≠ ⊤ := by exact h.2.1 x
/-- The first component $T$ of a proper scoring rule is not $-\infty$ on $(0, 1)$. -/
theorem IsProperScoringRule.first_ne_bot {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) {x : unitInterval} (hx0 : 0 < x) (hx1 : x < 1) : T x ≠ ⊥ := by
  exact (h.2.2.1 x hx0 hx1).1
/-- The second component $F$ of a proper scoring rule is not $-\infty$ on $(0, 1)$. -/
theorem IsProperScoringRule.second_ne_bot {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) {x : unitInterval} (hx0 : 0 < x) (hx1 : x < 1) : F x ≠ ⊥ := by
  exact (h.2.2.1 x hx0 hx1).2
/-- Propriety inequality $p T(q) + (1 - p) F(q) \le p T(p) + (1 - p) F(p)$ on $[0, 1]$. -/
theorem IsProperScoringRule.propriety {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (p q : unitInterval) :
    expectedScore T F p q ≤ expectedScore T F p p := by exact h.2.2.2 p q

/-- Propriety is invariant under adding a real constant to the first component $T$. -/
theorem isProperScoringRule_add_const_left_iff (T F : unitInterval → EReal) (C : ℝ) :
    IsProperScoringRule (fun x ↦ T x + (C : EReal)) F ↔ IsProperScoringRule T F := by
  simp only [isProperScoringRule_iff, ne_eq, EReal.add_coe_eq_top_iff, EReal.add_eq_bot_iff,
    EReal.coe_ne_bot, or_false, expectedScore_add_const_left,
    (EReal.addLECancellable_coe _).add_le_add_iff_right]

/-- Propriety is invariant under adding a real constant to the second component $F$. -/
theorem isProperScoringRule_add_const_right_iff (T F : unitInterval → EReal) (C : ℝ) :
    IsProperScoringRule T (fun x ↦ F x + (C : EReal)) ↔ IsProperScoringRule T F := by
  simp only [isProperScoringRule_iff, ne_eq, EReal.add_coe_eq_top_iff, EReal.add_eq_bot_iff,
    EReal.coe_ne_bot, or_false, expectedScore_add_const_right,
    (EReal.addLECancellable_coe _).add_le_add_iff_right]

/-! ### Endpoint finiteness and increment bounds -/

/-- For any proper scoring rule $(T, F)$, $T(x) \le T(1)$ for all $x \in [0, 1]$. -/
theorem IsProperScoringRule.le_first_one {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (x : unitInterval) : T x ≤ T 1 := by simpa using h.propriety 1 x

/-- For any proper scoring rule $(T, F)$, $F(x) \le F(0)$ for all $x \in [0, 1]$. -/
theorem IsProperScoringRule.le_second_zero {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (x : unitInterval) : F x ≤ F 0 := by simpa using h.propriety 0 x

/-- For any proper scoring rule $(T, F)$, the endpoint value $T(1)$ is finite (not $-\infty$). -/
theorem IsProperScoringRule.first_one_ne_bot {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) : T 1 ≠ ⊥ := by
  exact ne_bot_of_le_ne_bot (h.first_ne_bot midpointUnit_pos midpointUnit_lt_one)
    (h.le_first_one midpointUnit)

/-- For any proper scoring rule $(T, F)$, the endpoint value $F(0)$ is finite (not $-\infty$). -/
theorem IsProperScoringRule.second_zero_ne_bot {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) : F 0 ≠ ⊥ := by
  exact ne_bot_of_le_ne_bot (h.second_ne_bot midpointUnit_pos midpointUnit_lt_one)
    (h.le_second_zero midpointUnit)

/-- Real-valued form of the propriety inequality at points $p, q \in [0, 1]$ where $T$ and $F$ are
not $-\infty$. -/
theorem IsProperScoringRule.propriety_toReal {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) {p q : unitInterval}
    (hTp : T p ≠ ⊥) (hFp : F p ≠ ⊥) (hTq : T q ≠ ⊥) (hFq : F q ≠ ⊥) :
    (p : ℝ) * (T q).toReal + (1 - (p : ℝ)) * (F q).toReal ≤
      (p : ℝ) * (T p).toReal + (1 - (p : ℝ)) * (F p).toReal := by
  have hpq := h.propriety p q
  rw [expectedScore_eq_coe_toReal p (h.first_ne_top q) hTq (h.second_ne_top q) hFq,
    expectedScore_eq_coe_toReal p (h.first_ne_top p) hTp (h.second_ne_top p) hFp,
    EReal.coe_le_coe_iff] at hpq
  exact hpq

private lemma sub_toReal_le_div_one_sub_of_ne_bot {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) {x y : unitInterval} (hy1 : y < 1)
    (hTx : T x ≠ ⊥) (hFx : F x ≠ ⊥) (hTy : T y ≠ ⊥) (hFy : F y ≠ ⊥) :
    (F x).toReal - (F y).toReal ≤
      (y : ℝ) / (1 - (y : ℝ)) * ((T y).toReal - (T x).toReal) := by
  have hy_sub : 0 < 1 - (y : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hy1)
  have hprop := h.propriety_toReal hTy hFy hTx hFx
  rw [div_mul_eq_mul_div, le_div_iff₀ hy_sub]; linarith

/-- Lower increment bound on $(0, 1)$: for a proper scoring rule $(T, F)$ and
$0 < x < y < 1$,
$$\frac{x}{1 - x} (T(y) - T(x)) \le F(x) - F(y).$$ -/
theorem IsProperScoringRule.div_one_sub_mul_sub_toReal_le {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) {x y : unitInterval}
    (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1) :
    (x : ℝ) / (1 - (x : ℝ)) * ((T y).toReal - (T x).toReal) ≤
      (F x).toReal - (F y).toReal := by
  have hx1 : x < 1 := hxy.trans hy1; have hy0 : 0 < y := hx0.trans hxy
  have hbound := sub_toReal_le_div_one_sub_of_ne_bot h hx1
    (h.first_ne_bot hy0 hy1) (h.second_ne_bot hy0 hy1)
    (h.first_ne_bot hx0 hx1) (h.second_ne_bot hx0 hx1)
  linarith

/-- Upper increment bound on $(0, 1)$: for a proper scoring rule $(T, F)$ and
$0 < x < y < 1$,
$$F(x) - F(y) \le \frac{y}{1 - y} (T(y) - T(x)).$$ -/
theorem IsProperScoringRule.sub_toReal_le_div_one_sub_mul_sub_toReal {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) {x y : unitInterval}
    (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1) :
    (F x).toReal - (F y).toReal ≤
      (y : ℝ) / (1 - (y : ℝ)) * ((T y).toReal - (T x).toReal) := by
  have hx1 : x < 1 := hxy.trans hy1; have hy0 : 0 < y := hx0.trans hxy
  exact sub_toReal_le_div_one_sub_of_ne_bot h hy1
    (h.first_ne_bot hx0 hx1) (h.second_ne_bot hx0 hx1)
    (h.first_ne_bot hy0 hy1) (h.second_ne_bot hy0 hy1)

/-! ### Reflection duality -/

/-- Reflection $g^*(x) = g(1 - x)$ of a function $g : [0, 1] \to [-\infty, \infty]$ across the
midpoint of the unit interval. -/
def dualRule (g : unitInterval → EReal) : unitInterval → EReal :=
  fun x ↦ g (unitInterval.symm x)

theorem dualRule_def (g : unitInterval → EReal) :
    dualRule g = fun x ↦ g (unitInterval.symm x) := by rfl

@[simp, grind =]
theorem dualRule_apply (g : unitInterval → EReal) (x : unitInterval) :
    dualRule g x = g (unitInterval.symm x) := by rfl

@[simp] theorem dualRule_dualRule (g : unitInterval → EReal) : dualRule (dualRule g) = g := by
  ext x; simp
/-- Evaluation of the reflected rule $g^*$ at $0$ gives $g(1)$. -/
theorem dualRule_zero (g : unitInterval → EReal) : dualRule g 0 = g 1 := by simp

/-- Evaluation of the reflected rule $g^*$ at $1$ gives $g(0)$. -/
theorem dualRule_one (g : unitInterval → EReal) : dualRule g 1 = g 0 := by simp

/-- Reflection exchanges monotone non-decreasing and monotone non-increasing functions on
`[0, 1]`. -/
theorem monotone_dualRule_iff {g : unitInterval → EReal} :
    Monotone (dualRule g) ↔ Antitone g := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h (unitInterval.symm_le_symm.mpr hxy)⟩
  simpa using h (unitInterval.symm_le_symm.mpr hxy)

/-- Reflection exchanges monotone non-increasing and monotone non-decreasing functions on
`[0, 1]`. -/
theorem antitone_dualRule_iff {g : unitInterval → EReal} :
    Antitone (dualRule g) ↔ Monotone g := by
  rw [← monotone_dualRule_iff, dualRule_dualRule]

/-- Continuity of $g^*$ at $0$ is equivalent to continuity of $g$ at $1$. -/
theorem continuousAt_dualRule_zero_iff {g : unitInterval → EReal} :
    ContinuousAt (dualRule g) 0 ↔ ContinuousAt g 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : ContinuousAt (dualRule (dualRule g)) 1 :=
      ContinuousAt.comp (by simpa using h) unitInterval.continuous_symm.continuousAt
    simpa only [dualRule_dualRule] using hcomp
  · exact ContinuousAt.comp (by simpa using h) unitInterval.continuous_symm.continuousAt

/-- Continuity of $g^*$ at $1$ is equivalent to continuity of $g$ at $0$. -/
theorem continuousAt_dualRule_one_iff {g : unitInterval → EReal} :
    ContinuousAt (dualRule g) 1 ↔ ContinuousAt g 0 := by
  rw [← continuousAt_dualRule_zero_iff, dualRule_dualRule]

/-- Expected score of the reflected pair $(F^*, T^*)$ at $(p, q)$ equals the expected score of
$(T, F)$ at $(1 - p, 1 - q)$. -/
@[simp, grind =]
theorem expectedScore_dualRule (T F : unitInterval → EReal) (p q : unitInterval) :
    expectedScore (dualRule F) (dualRule T) p q =
      expectedScore T F (unitInterval.symm p) (unitInterval.symm q) := by
  rw [expectedScore_def, expectedScore_def, dualRule_apply, dualRule_apply,
    unitInterval.coe_symm_eq, add_comm]
  congr 2; ring_nf

/-- Reflection duality for single-event scoring rules: $(F^*, T^*)$ is a proper scoring rule if and
only if $(T, F)$ is a proper scoring rule, where $g^*(x) = g(1 - x)$. -/
theorem isProperScoringRule_dualRule_iff {T F : unitInterval → EReal} :
    IsProperScoringRule (dualRule F) (dualRule T) ↔ IsProperScoringRule T F := by
  have aux : ∀ A B : unitInterval → EReal,
      IsProperScoringRule A B → IsProperScoringRule (dualRule B) (dualRule A) := by
    intro A B h
    refine ⟨fun x ↦ h.second_ne_top _, fun x ↦ h.first_ne_top _, fun x hx0 hx1 ↦ ?_,
      fun p q ↦ ?_⟩
    · have hsx0 : 0 < unitInterval.symm x := by
        rw [unitInterval.pos_iff_ne_zero, ne_eq, unitInterval.symm_eq_zero]
        exact unitInterval.lt_one_iff_ne_one.mp hx1
      have hsx1 : unitInterval.symm x < 1 := by
        rw [unitInterval.lt_one_iff_ne_one, ne_eq, unitInterval.symm_eq_one]
        exact unitInterval.pos_iff_ne_zero.mp hx0
      exact ⟨h.second_ne_bot hsx0 hsx1, h.first_ne_bot hsx0 hsx1⟩
    · rw [expectedScore_dualRule, expectedScore_dualRule]; exact h.propriety _ _
  exact ⟨fun h ↦ by simpa only [dualRule_dualRule] using aux (dualRule F) (dualRule T) h, aux T F⟩

/-! ### Monotonicity and boundary continuity / jump laws -/

/-- Schervish monotonicity of the first component: for every proper scoring rule $(T, F)$, $T$ is
monotone non-decreasing on $[0, 1]$. -/
theorem IsProperScoringRule.monotone_first {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) : Monotone T := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases hy1 : y = 1
  · exact hy1 ▸ h.le_first_one x
  have hy_lt1 : y < 1 := unitInterval.lt_one_iff_ne_one.mpr hy1
  have hy0 : 0 < y := lt_of_le_of_lt x.2.1 hlt
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hT0 : T 0 = ⊥
    · simp [hT0]
    have hF_le : (F y).toReal ≤ (F 0).toReal :=
      EReal.toReal_le_toReal (h.le_second_zero y) (h.second_ne_bot hy0 hy_lt1) (h.second_ne_top 0)
    have hbound := sub_toReal_le_div_one_sub_of_ne_bot h hy_lt1
      hT0 h.second_zero_ne_bot (h.first_ne_bot hy0 hy_lt1) (h.second_ne_bot hy0 hy_lt1)
    have hy_div_pos : 0 < (y : ℝ) / (1 - (y : ℝ)) :=
      div_pos (unitInterval.coe_pos.mpr hy0) (sub_pos.mpr (unitInterval.coe_lt_one.mpr hy_lt1))
    have hT_sub : 0 ≤ (T y).toReal - (T 0).toReal :=
      nonneg_of_mul_nonneg_right (by linarith) hy_div_pos
    rw [← EReal.coe_toReal (h.first_ne_top 0) hT0,
      ← EReal.coe_toReal (h.first_ne_top y) (h.first_ne_bot hy0 hy_lt1), EReal.coe_le_coe_iff]
    linarith
  · have hx_pos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx0
    have hx_lt1 : x < 1 := hlt.trans hy_lt1
    have h1 := h.div_one_sub_mul_sub_toReal_le hx_pos hlt hy_lt1
    have h2 := h.sub_toReal_le_div_one_sub_mul_sub_toReal hx_pos hlt hy_lt1
    have hdiff_pos : 0 < (y : ℝ) / (1 - (y : ℝ)) - (x : ℝ) / (1 - (x : ℝ)) := by
      have hx_sub : 0 < 1 - (x : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hx_lt1)
      have hy_sub : 0 < 1 - (y : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hy_lt1)
      have hxy_real : (x : ℝ) < (y : ℝ) := hlt
      rw [div_sub_div _ _ hy_sub.ne' hx_sub.ne']
      exact div_pos (by linarith) (mul_pos hy_sub hx_sub)
    have hT_sub : 0 ≤ (T y).toReal - (T x).toReal :=
      nonneg_of_mul_nonneg_right (by linarith) hdiff_pos
    rw [← EReal.coe_toReal (h.first_ne_top x) (h.first_ne_bot hx_pos hx_lt1),
      ← EReal.coe_toReal (h.first_ne_top y) (h.first_ne_bot hy0 hy_lt1), EReal.coe_le_coe_iff]
    linarith

/-- Schervish antitonicity of the second component: for every proper scoring rule $(T, F)$, $F$ is
monotone non-increasing on $[0, 1]$. -/
theorem IsProperScoringRule.antitone_second {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) : Antitone F := by
  exact monotone_dualRule_iff.mp (isProperScoringRule_dualRule_iff.mpr h).monotone_first

/-- If $(T, F)$ is a proper scoring rule with $T(0) \neq -\infty$, then $F$ is continuous at $0$. -/
theorem IsProperScoringRule.continuousAt_second_zero_of_first_zero_ne_bot
    {T F : unitInterval → EReal} (h : IsProperScoringRule T F) (hT0 : T 0 ≠ ⊥) :
    ContinuousAt F 0 := by
  rw [ContinuousAt, ← EReal.coe_toReal (h.second_ne_top 0) h.second_zero_ne_bot]
  have hmem : {p : unitInterval | p < midpointUnit} ∈ 𝓝 (0 : unitInterval) :=
    isOpen_Iio.mem_nhds midpointUnit_pos
  have hFp_bot : ∀ {p : unitInterval}, p ≤ midpointUnit → F p ≠ ⊥ := fun hp ↦
    ne_bot_of_le_ne_bot (h.second_ne_bot midpointUnit_pos midpointUnit_lt_one)
      (h.antitone_second hp)
  have hreal : Tendsto (fun p : unitInterval ↦ (F p).toReal) (𝓝 0) (𝓝 (F 0).toReal) := by
    have hupper : Tendsto
        (fun p : unitInterval ↦
          (F 0).toReal - ((p : ℝ) / (1 - (p : ℝ))) * ((T midpointUnit).toReal - (T 0).toReal))
        (𝓝 0) (𝓝 (F 0).toReal) := by
      have hp : ContinuousAt (fun p : unitInterval ↦ (p : ℝ)) 0 :=
        continuous_subtype_val.continuousAt
      have hc : ContinuousAt
          (fun p : unitInterval ↦
            (F 0).toReal - ((p : ℝ) / (1 - (p : ℝ))) * ((T midpointUnit).toReal - (T 0).toReal))
          0 :=
        continuousAt_const.sub ((hp.div₀ (continuousAt_const.sub hp) (by norm_num)).mul
          continuousAt_const)
      simpa using hc.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
    · filter_upwards [hmem] with p hp
      have hTp_bot : T p ≠ ⊥ := ne_bot_of_le_ne_bot hT0 (h.monotone_first p.2.1)
      have hbound := sub_toReal_le_div_one_sub_of_ne_bot h (hp.trans midpointUnit_lt_one)
        hT0 h.second_zero_ne_bot hTp_bot (hFp_bot hp.le)
      have hTp_le : (T p).toReal ≤ (T midpointUnit).toReal :=
        EReal.toReal_le_toReal (h.monotone_first hp.le) hTp_bot (h.first_ne_top midpointUnit)
      have hdiv_nonneg : 0 ≤ (p : ℝ) / (1 - (p : ℝ)) :=
        div_nonneg p.2.1 (unitInterval.one_sub_nonneg p)
      have hmul_le :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hTp_le (T 0).toReal) hdiv_nonneg
      linarith
    · filter_upwards [hmem] with p hp
      exact EReal.toReal_le_toReal (h.le_second_zero p) (hFp_bot hp.le) (h.second_ne_top 0)
  refine (EReal.tendsto_coe.mpr hreal).congr' ?_
  filter_upwards [hmem] with p hp using EReal.coe_toReal (h.second_ne_top p) (hFp_bot hp.le)

/-- Dual boundary continuity law: if $(T, F)$ is a proper scoring rule with $F(1) \neq -\infty$,
then $T$ is continuous at $1$. -/
theorem IsProperScoringRule.continuousAt_first_one_of_second_one_ne_bot
    {T F : unitInterval → EReal} (h : IsProperScoringRule T F) (hF1 : F 1 ≠ ⊥) :
    ContinuousAt T 1 := by
  rw [← continuousAt_dualRule_zero_iff]
  exact (isProperScoringRule_dualRule_iff.mpr h).continuousAt_second_zero_of_first_zero_ne_bot
    (by simpa using hF1)

/-- If $(T, F)$ is a proper scoring rule and $T$ is not continuous at $1$, then $F(1) = -\infty$. -/
theorem IsProperScoringRule.second_one_eq_bot_of_not_continuousAt_first_one
    {T F : unitInterval → EReal} (h : IsProperScoringRule T F) (hT1 : ¬ ContinuousAt T 1) :
    F 1 = ⊥ := by
  by_contra hF1; exact hT1 (h.continuousAt_first_one_of_second_one_ne_bot hF1)

/-- Dual $-\infty$-forcing law: if $(T, F)$ is a proper scoring rule and $F$ is not continuous at
$0$, then $T(0) = -\infty$. -/
theorem IsProperScoringRule.first_zero_eq_bot_of_not_continuousAt_second_zero
    {T F : unitInterval → EReal} (h : IsProperScoringRule T F) (hF0 : ¬ ContinuousAt F 0) :
    T 0 = ⊥ := by
  by_contra hT0; exact hF0 (h.continuousAt_second_zero_of_first_zero_ne_bot hT0)

/-! ### Uniqueness up to a constant and `[0, 1)` jump / counterexample -/

private lemma uniformPartitionPoint_mem {a b : unitInterval} (hab : a ≤ b) {m k : ℕ}
    (hk : k ≤ m) : (a : ℝ) + ((k : ℝ) / (m : ℝ)) * ((b : ℝ) - (a : ℝ)) ∈ unitInterval := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have h0 : 0 ≤ (k : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg k) hm.le
  have h1 := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm.le) hba
  exact ⟨by nlinarith [a.2.1], by linarith [b.2.2]⟩

private lemma toReal_sub_toReal_eq_of_lt {T F K : unitInterval → EReal}
    (hF : IsProperScoringRule T F) (hK : IsProperScoringRule T K)
    {a b : unitInterval} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    (F a).toReal - (K a).toReal = (F b).toReal - (K b).toReal := by
  let D : unitInterval → ℝ := fun x ↦ (F x).toReal - (K x).toReal
  change D a = D b
  have hab_real : (a : ℝ) < (b : ℝ) := hab
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  let M : ℝ := ((b : ℝ) - (a : ℝ)) * ((T b).toReal - (T a).toReal) / (1 - (b : ℝ)) ^ 2
  have hbound : ∀ n : ℕ, |D a - D b| ≤ M / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    let m : ℕ := n + 1
    have hm_pos : 0 < (m : ℝ) := by positivity
    let pt : ℕ → unitInterval := fun k ↦
      if hk : k ≤ m then ⟨(a : ℝ) + ((k : ℝ) / (m : ℝ)) * ((b : ℝ) - (a : ℝ)),
        uniformPartitionPoint_mem hab.le hk⟩ else b
    have hpt_coe : ∀ {k : ℕ}, k ≤ m →
        (pt k : ℝ) = (a : ℝ) + ((k : ℝ) / (m : ℝ)) * ((b : ℝ) - (a : ℝ)) := fun hk ↦ by
      simp [pt, hk]
    have hpt_zero : pt 0 = a := by ext; simp [hpt_coe (Nat.zero_le m)]
    have hpt_m : pt m = b := by ext; rw [hpt_coe le_rfl, div_self hm_pos.ne']; ring
    have hpt_bounds : ∀ {k : ℕ}, k ≤ m → a ≤ pt k ∧ pt k ≤ b := fun {k} hk ↦ by
      have h0 : 0 ≤ (k : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg k) hm_pos.le
      have h1 := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm_pos.le)
        (sub_pos.mpr hab_real).le
      exact ⟨Subtype.coe_le_coe.mp (by rw [hpt_coe hk]; nlinarith),
        Subtype.coe_le_coe.mp (by rw [hpt_coe hk]; linarith)⟩
    have hstep : ∀ k ∈ Finset.range m,
        |D (pt k) - D (pt (k + 1))| ≤
          (((b : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (b : ℝ)) ^ 2)) *
            ((T (pt (k + 1))).toReal - (T (pt k)).toReal) := fun k hk ↦ by
      have hk_lt : k < m := Finset.mem_range.mp hk
      let u := pt k; let v := pt (k + 1)
      have hu_pos : 0 < u := lt_of_lt_of_le ha0 (hpt_bounds hk_lt.le).1
      have hv_le_b : v ≤ b := (hpt_bounds hk_lt).2
      have hv_lt1 : v < 1 := lt_of_le_of_lt hv_le_b hb1
      have huv_diff : (v : ℝ) - (u : ℝ) = ((b : ℝ) - (a : ℝ)) / (m : ℝ) := by
        have hv_coe := hpt_coe (k := k + 1) hk_lt
        have hu_coe := hpt_coe (k := k) hk_lt.le
        rw [show (v : ℝ) = (pt (k + 1) : ℝ) from rfl, show (u : ℝ) = (pt k : ℝ) from rfl,
          hv_coe, hu_coe, Nat.cast_add, Nat.cast_one]
        field_simp; ring
      have huv : u < v := Subtype.coe_lt_coe.mp
        (by linarith [div_pos (sub_pos.mpr hab_real) hm_pos])
      have hFl := hF.div_one_sub_mul_sub_toReal_le hu_pos huv hv_lt1
      have hFu := hF.sub_toReal_le_div_one_sub_mul_sub_toReal hu_pos huv hv_lt1
      have hKl := hK.div_one_sub_mul_sub_toReal_le hu_pos huv hv_lt1
      have hKu := hK.sub_toReal_le_div_one_sub_mul_sub_toReal hu_pos huv hv_lt1
      have habs : |D u - D v| ≤
          ((v : ℝ) / (1 - (v : ℝ)) - (u : ℝ) / (1 - (u : ℝ))) *
            ((T v).toReal - (T u).toReal) := by
        change |((F u).toReal - (K u).toReal) - ((F v).toReal - (K v).toReal)| ≤ _
        rw [abs_le]; constructor <;> linarith
      have hu_lt1 : u < 1 := huv.trans hv_lt1
      have hu_sub : 0 < 1 - (u : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hu_lt1)
      have hv_sub : 0 < 1 - (v : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hv_lt1)
      have hT_nonneg : 0 ≤ (T v).toReal - (T u).toReal :=
        sub_nonneg.mpr (EReal.toReal_le_toReal (hF.monotone_first huv.le)
          (hF.first_ne_bot hu_pos hu_lt1) (hF.first_ne_top v))
      have hdenom_eq : (v : ℝ) / (1 - (v : ℝ)) - (u : ℝ) / (1 - (u : ℝ)) =
          ((v : ℝ) - (u : ℝ)) / ((1 - (u : ℝ)) * (1 - (v : ℝ))) := by
        have := hu_sub.ne'; have := hv_sub.ne'; field_simp; ring
      have hsq : (1 - (b : ℝ)) ^ 2 ≤ (1 - (u : ℝ)) * (1 - (v : ℝ)) := by
        rw [sq]
        exact mul_le_mul (sub_le_sub_left (Subtype.coe_le_coe.mpr (hpt_bounds hk_lt.le).2) 1)
          (sub_le_sub_left (Subtype.coe_le_coe.mpr hv_le_b) 1) h1b_pos.le hu_sub.le
      have hquot : (v : ℝ) / (1 - (v : ℝ)) - (u : ℝ) / (1 - (u : ℝ)) ≤
          ((b : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (b : ℝ)) ^ 2) := by
        rw [hdenom_eq, huv_diff, div_div]
        exact div_le_div_of_nonneg_left (sub_pos.mpr hab_real).le
          (mul_pos hm_pos (sq_pos_of_pos h1b_pos)) (mul_le_mul_of_nonneg_left hsq hm_pos.le)
      exact habs.trans (mul_le_mul_of_nonneg_right hquot hT_nonneg)
    have htelD : ∑ k ∈ Finset.range m, (D (pt k) - D (pt (k + 1))) = D a - D b := by
      rw [Finset.sum_range_sub' (fun k ↦ D (pt k)) m, hpt_zero, hpt_m]
    have htelT : ∑ k ∈ Finset.range m, ((T (pt (k + 1))).toReal - (T (pt k)).toReal) =
        (T b).toReal - (T a).toReal := by
      rw [Finset.sum_range_sub (fun k ↦ (T (pt k)).toReal) m, hpt_m, hpt_zero]
    calc
      |D a - D b| = |∑ k ∈ Finset.range m, (D (pt k) - D (pt (k + 1)))| := by rw [htelD]
      _ ≤ ∑ k ∈ Finset.range m, |D (pt k) - D (pt (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m,
            (((b : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (b : ℝ)) ^ 2)) *
              ((T (pt (k + 1))).toReal - (T (pt k)).toReal) := Finset.sum_le_sum hstep
      _ = (((b : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (b : ℝ)) ^ 2)) *
            ∑ k ∈ Finset.range m, ((T (pt (k + 1))).toReal - (T (pt k)).toReal) := by
          rw [← Finset.mul_sum]
      _ = M / (m : ℝ) := by rw [htelT]; dsimp only [M]; field_simp
  by_contra hne
  have habs_pos : 0 < |D a - D b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / |D a - D b|)
  have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn1_gt : M / |D a - D b| < ((n + 1 : ℕ) : ℝ) := by push_cast at hn ⊢; linarith
  have hlt : M / ((n + 1 : ℕ) : ℝ) < |D a - D b| := by
    rw [div_lt_iff₀ hn1_pos, mul_comm, ← div_lt_iff₀ habs_pos]; exact hn1_gt
  linarith [hbound n]

/-- Real-difference form of interior uniqueness: if $(T, F)$ and $(T, K)$ are proper scoring rules
sharing the same first component $T$, then $(F x).\mathrm{toReal} - (K x).\mathrm{toReal}$ is
constant across all $x \in (0, 1)$. -/
theorem toReal_sub_toReal_eq_const_on_Ioo_of_isProperScoringRule {T F K : unitInterval → EReal}
    (hF : IsProperScoringRule T F) (hK : IsProperScoringRule T K) :
    ∃ C : ℝ, ∀ x : unitInterval, 0 < x → x < 1 → (F x).toReal - (K x).toReal = C := by
  refine ⟨(F midpointUnit).toReal - (K midpointUnit).toReal, fun x hx0 hx1 ↦ ?_⟩
  rcases lt_trichotomy x midpointUnit with hlt | rfl | hgt
  · exact toReal_sub_toReal_eq_of_lt hF hK hx0 hlt midpointUnit_lt_one
  · rfl
  · exact (toReal_sub_toReal_eq_of_lt hF hK midpointUnit_pos hgt hx1).symm

/-- Unconditional interior uniqueness up to a real constant: if $(T, F)$ and $(T, K)$ are both
proper single-event scoring rules, then there exists $C \in \mathbb{R}$ such that
$F(x) = K(x) + C$ for all $x \in (0, 1)$. -/
theorem sub_eq_const_on_Ioo_of_isProperScoringRule {T F K : unitInterval → EReal}
    (hF : IsProperScoringRule T F) (hK : IsProperScoringRule T K) :
    ∃ C : ℝ, ∀ x : unitInterval, 0 < x → x < 1 → F x = K x + (C : EReal) := by
  obtain ⟨C, hC⟩ := toReal_sub_toReal_eq_const_on_Ioo_of_isProperScoringRule hF hK
  refine ⟨C, fun x hx0 hx1 ↦ ?_⟩
  rw [← EReal.coe_toReal (hF.second_ne_top x) (hF.second_ne_bot hx0 hx1),
    ← EReal.coe_toReal (hK.second_ne_top x) (hK.second_ne_bot hx0 hx1), ← EReal.coe_add]
  congr 1; linarith [hC x hx0 hx1]

/-- General boundary jump relation at $x = 0$: if $(T, F)$ and $(T, K)$ are proper scoring rules
and $F$ is continuous at $0$, then there exist $C \in \mathbb{R}$ and $c_0 \ge 0$ such that
$K(x) = F(x) + C$ on $(0, 1)$ and $K(0) = F(0) + C + c_0$. -/
theorem exists_const_and_jump_at_zero_of_continuousAt_zero {T F K : unitInterval → EReal}
    (hF : IsProperScoringRule T F) (hK : IsProperScoringRule T K) (hF0 : ContinuousAt F 0) :
    ∃ C c₀ : ℝ, 0 ≤ c₀ ∧
      (∀ x : unitInterval, 0 < x → x < 1 → K x = F x + (C : EReal)) ∧
      K 0 = F 0 + (C : EReal) + (c₀ : EReal) := by
  obtain ⟨C, hC⟩ := sub_eq_const_on_Ioo_of_isProperScoringRule hK hF
  have hF_seq : Tendsto (fun n ↦ (F (rightApproachSeq n)).toReal + C) atTop
      (𝓝 ((F 0).toReal + C)) :=
    ((EReal.tendsto_toReal (hF.second_ne_top 0) hF.second_zero_ne_bot).comp
      (hF0.tendsto.comp tendsto_rightApproachSeq)).add_const C
  have hle_seq : ∀ n, (F (rightApproachSeq n)).toReal + C ≤ (K 0).toReal := fun n ↦ by
    have hn0 := rightApproachSeq_pos n; have hn1 := rightApproachSeq_lt_one n
    have hEq := hC (rightApproachSeq n) hn0 hn1
    rw [← EReal.coe_toReal (hK.second_ne_top _) (hK.second_ne_bot hn0 hn1),
      ← EReal.coe_toReal (hF.second_ne_top _) (hF.second_ne_bot hn0 hn1),
      ← EReal.coe_add] at hEq
    rw [← EReal.coe_eq_coe_iff.mp hEq]
    exact EReal.toReal_le_toReal (hK.le_second_zero _) (hK.second_ne_bot hn0 hn1)
      (hK.second_ne_top 0)
  have hle : (F 0).toReal + C ≤ (K 0).toReal := le_of_tendsto' hF_seq hle_seq
  let c₀ : ℝ := (K 0).toReal - ((F 0).toReal + C)
  have hK0_eq : (K 0).toReal = (F 0).toReal + C + c₀ := by dsimp only [c₀]; ring
  refine ⟨C, c₀, sub_nonneg.mpr hle, hC, ?_⟩
  rw [← EReal.coe_toReal (hK.second_ne_top 0) hK.second_zero_ne_bot,
    ← EReal.coe_toReal (hF.second_ne_top 0) hF.second_zero_ne_bot, hK0_eq,
    EReal.coe_add, EReal.coe_add]

/-- Uniqueness up to a real constant on $[0, 1)$ under continuity at $0$: if $(T, F)$ and $(T, K)$
are both proper scoring rules and both $F$ and $K$ are continuous at $0$, then there exists
$C \in \mathbb{R}$ such that $F(x) = K(x) + C$ for all $x \in [0, 1)$. -/
theorem sub_eq_const_on_Ico_of_continuousAt_zero {T F K : unitInterval → EReal}
    (hF : IsProperScoringRule T F) (hK : IsProperScoringRule T K)
    (hF0 : ContinuousAt F 0) (hK0 : ContinuousAt K 0) :
    ∃ C : ℝ, ∀ x : unitInterval, x < 1 → F x = K x + (C : EReal) := by
  obtain ⟨C, c₀, hc₀, hC, h0⟩ := exists_const_and_jump_at_zero_of_continuousAt_zero hK hF hK0
  obtain ⟨C', c₀', hc₀', hC', h0'⟩ := exists_const_and_jump_at_zero_of_continuousAt_zero hF hK hF0
  have hCC' : C + C' = 0 := by
    have hm := hC midpointUnit midpointUnit_pos midpointUnit_lt_one
    have hm' := hC' midpointUnit midpointUnit_pos midpointUnit_lt_one
    rw [hm, ← EReal.coe_toReal (hK.second_ne_top _)
      (hK.second_ne_bot midpointUnit_pos midpointUnit_lt_one), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hm'
    linarith
  have hc₀_zero : c₀ = 0 := by
    rw [h0, ← EReal.coe_toReal (hK.second_ne_top 0) hK.second_zero_ne_bot] at h0'
    simp only [← EReal.coe_add, EReal.coe_eq_coe_iff] at h0'
    linarith
  refine ⟨C, fun x hx1 ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [h0, hc₀_zero]
  · exact hC x (unitInterval.pos_iff_ne_zero.mpr hx0) hx1

/-- Uniqueness up to a real constant on $[0, 1)$ when $T(0) \neq -\infty$: if $(T, F)$ and $(T, K)$
are both proper scoring rules and $T(0) \neq -\infty$, then there exists $C \in \mathbb{R}$ such
that $F(x) = K(x) + C$ for all $x \in [0, 1)$. -/
theorem sub_eq_const_on_Ico_of_first_zero_ne_bot {T F K : unitInterval → EReal}
    (hF : IsProperScoringRule T F) (hK : IsProperScoringRule T K) (hT0 : T 0 ≠ ⊥) :
    ∃ C : ℝ, ∀ x : unitInterval, x < 1 → F x = K x + (C : EReal) := by
  exact sub_eq_const_on_Ico_of_continuousAt_zero hF hK
    (hF.continuousAt_second_zero_of_first_zero_ne_bot hT0)
    (hK.continuousAt_second_zero_of_first_zero_ne_bot hT0)

/-- Boundary jump bound at $x = 1$: if $(T, F)$ and $(T, K)$ are proper scoring rules, $F$ is
continuous at $1$ with $F(1) \neq -\infty$, and $K(x) = F(x) + C$ for all $x < 1$, then
$K(1) \le F(1) + C$. -/
theorem IsProperScoringRule.le_add_const_at_one_of_continuousAt_one {T F K : unitInterval → EReal}
    (hF : IsProperScoringRule T F) (hK : IsProperScoringRule T K)
    (hF1 : ContinuousAt F 1) (hF1_bot : F 1 ≠ ⊥) {C : ℝ}
    (hC : ∀ x : unitInterval, x < 1 → K x = F x + (C : EReal)) :
    K 1 ≤ F 1 + (C : EReal) := by
  by_cases hK1 : K 1 = ⊥
  · simp [hK1]
  let leftSeq : ℕ → unitInterval := fun n ↦ unitInterval.symm (rightApproachSeq n)
  have htend_left : Tendsto leftSeq atTop (𝓝 (1 : unitInterval)) := by
    have hcomp :=
      (Continuous.continuousAt unitInterval.continuous_symm).tendsto.comp tendsto_rightApproachSeq
    simpa only [Function.comp_def, unitInterval.symm_zero] using hcomp
  have hF_seq : Tendsto (fun n ↦ (F (leftSeq n)).toReal + C) atTop (𝓝 ((F 1).toReal + C)) :=
    ((EReal.tendsto_toReal (hF.second_ne_top 1) hF1_bot).comp
      (hF1.tendsto.comp htend_left)).add_const C
  have hge_seq : ∀ n, (K 1).toReal ≤ (F (leftSeq n)).toReal + C := fun n ↦ by
    have hn0 : 0 < leftSeq n := by
      rw [unitInterval.pos_iff_ne_zero, ne_eq, unitInterval.symm_eq_zero]
      exact unitInterval.lt_one_iff_ne_one.mp (rightApproachSeq_lt_one n)
    have hn1 : leftSeq n < 1 := by
      rw [unitInterval.lt_one_iff_ne_one, ne_eq, unitInterval.symm_eq_one]
      exact unitInterval.pos_iff_ne_zero.mp (rightApproachSeq_pos n)
    have hEq := hC (leftSeq n) hn1
    rw [← EReal.coe_toReal (hK.second_ne_top _) (hK.second_ne_bot hn0 hn1),
      ← EReal.coe_toReal (hF.second_ne_top _) (hF.second_ne_bot hn0 hn1),
      ← EReal.coe_add] at hEq
    rw [← EReal.coe_eq_coe_iff.mp hEq]
    exact EReal.toReal_le_toReal (hK.antitone_second (leftSeq n).2.2) hK1 (hK.second_ne_top _)
  rw [← EReal.coe_toReal (hK.second_ne_top 1) hK1,
    ← EReal.coe_toReal (hF.second_ne_top 1) hF1_bot, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr (ge_of_tendsto' hF_seq hge_seq)

/-! ### Counterexample to constant difference on `[0, 1)` when `T 0 = ⊥` -/

private def counterexampleStepRule (z : ℝ) : unitInterval → EReal :=
  fun x ↦ if x = 0 then (z : EReal) else ((-2 : ℝ) : EReal)

private lemma isProperScoringRule_counterexampleStep {z : ℝ} (hz : (-2 : ℝ) ≤ z) :
    IsProperScoringRule (fun x ↦ if x = 0 then ⊥ else ((-1 : ℝ) : EReal))
      (counterexampleStepRule z) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx0 _ ↦ ?_, fun p q ↦ ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]; exact EReal.coe_ne_top _
  · by_cases hx : x = 0 <;>
      (simp only [counterexampleStepRule, hx, ↓reduceIte]; exact EReal.coe_ne_top _)
  · simp only [counterexampleStepRule, unitInterval.pos_iff_ne_zero.mp hx0, ↓reduceIte]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
  · by_cases hp : p = 0
    · subst hp; rw [expectedScore_zero_left, expectedScore_zero_left]
      by_cases hq : q = 0
      · simp [counterexampleStepRule, hq]
      · simp only [counterexampleStepRule, hq, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr hz
    · have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
      by_cases hq : q = 0
      · subst hq
        rw [expectedScore_def, ite_eq_left rfl, EReal.coe_mul_bot_of_pos hp_pos, EReal.bot_add]
        exact bot_le
      · simp [expectedScore_def, counterexampleStepRule, hp, hq]

/-- Counterexample showing that two proper single-event scoring rules $(T, F)$ and $(T, K)$ sharing
the same first component $T$ need not differ by a constant on $[0, 1)$ when $T(0) = -\infty$, even
when $T, F, K$ are strictly negative everywhere on $[0, 1]$ and $K$ is finite everywhere. -/
theorem exists_isProperScoringRule_not_const_diff_on_Ico :
    ∃ T F K : unitInterval → EReal,
      (∀ x, T x < 0 ∧ F x < 0 ∧ K x < 0) ∧ (∀ x, K x ≠ ⊥) ∧
      IsProperScoringRule T F ∧ IsProperScoringRule T K ∧
      ¬ ∃ C : EReal, ∀ x : unitInterval, x < 1 → F x = K x + C := by
  refine ⟨fun x ↦ if x = 0 then ⊥ else ((-1 : ℝ) : EReal),
    counterexampleStepRule (-2), counterexampleStepRule (-1), fun x ↦ ?_, fun x ↦ ?_,
    isProperScoringRule_counterexampleStep le_rfl,
    isProperScoringRule_counterexampleStep (by norm_num), ?_⟩
  · by_cases hx : x = 0 <;> simp [counterexampleStepRule, hx]
  · by_cases hx : x = 0 <;>
      (simp only [counterexampleStepRule, hx, ↓reduceIte]; exact EReal.coe_ne_bot _)
  · rintro ⟨C, hC⟩
    have h0 := hC 0 zero_lt_one
    have hm_ne : midpointUnit ≠ 0 := unitInterval.pos_iff_ne_zero.mp midpointUnit_pos
    have hm := hC midpointUnit midpointUnit_lt_one
    simp only [counterexampleStepRule, ↓reduceIte, hm_ne] at h0 hm
    induction C with
    | bot => rw [EReal.add_bot] at h0; exact EReal.coe_ne_bot _ h0
    | top => rw [EReal.coe_add_top] at h0; exact EReal.coe_ne_top _ h0
    | coe c => rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h0 hm; linarith

/-- Real-constant specialization of `exists_isProperScoringRule_not_const_diff_on_Ico`: when
$T(0) = -\infty$, two proper scoring rules $(T, F)$ and $(T, K)$ need not satisfy
$F(x) = K(x) + C$ on $[0, 1)$ for any $C \in \mathbb{R}$. -/
theorem exists_isProperScoringRule_not_real_const_diff_on_Ico :
    ∃ T F K : unitInterval → EReal,
      (∀ x, T x < 0 ∧ F x < 0 ∧ K x < 0) ∧ (∀ x, K x ≠ ⊥) ∧
      IsProperScoringRule T F ∧ IsProperScoringRule T K ∧
      ¬ ∃ C : ℝ, ∀ x : unitInterval, x < 1 → F x = K x + (C : EReal) := by
  obtain ⟨T, F, K, hneg, hKbot, hF, hK, hnot⟩ := exists_isProperScoringRule_not_const_diff_on_Ico
  exact ⟨T, F, K, hneg, hKbot, hF, hK, fun ⟨C, hC⟩ ↦ hnot ⟨(C : EReal), hC⟩⟩

end Papers.arxiv_2603_00750
