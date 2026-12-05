module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Bojan Mohar, Shivaramakrishna
   Pragada, "An improved bound for the strong clique index of graphs", arXiv:2607.02698,
   https://arxiv.org/abs/2607.02698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.OrderClosed

/-!
# Quartic Polynomial Family `polyP` and Optimal Threshold `betaStar`

This module formalizes the algebraic and analytic properties of the one-parameter quartic
polynomial family
`P_β(x) = β x^4 + (2β - 1) x^3 + β^2 x^2 + β(2β - 1) x + β^2`
and the optimal constant
`β* = inf { β ∈ [0, 1] | ∀ x ≥ 0, P_β(x) ≥ 0 }`
governing the bipartite edge-clique bound in the square of a line graph.

All proofs rely solely on standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2607.02698».polyP`: the quartic polynomial `P_β(x)` in `x` parametrized by `β`.
* `Papers.«arxiv-2607.02698».betaBound`: the explicit rational upper bound `620 / 1987`.
* `Papers.«arxiv-2607.02698».admissibleBetaSet`: the closed subset of `β ∈ [0, 1]` for which
  `P_β(x) ≥ 0` on `[0, ∞)`.
* `Papers.«arxiv-2607.02698».betaStar`: the least admissible parameter `sInf admissibleBetaSet`.

## Main Results

* `Papers.«arxiv-2607.02698».quarter_interval_polyP_nonneg_eq_empty`: no parameter `β ∈ [0, 1/4]`
  makes `P_β(x) ≥ 0` for all `x ≥ 0`, since `P_β(1) = 4β^2 + 2β - 1 < 0` on `[0, 1/4]`.
* `Papers.«arxiv-2607.02698».polyP_lt_polyP`: strict monotonicity of `β ↦ P_β(x)` on `[1/4, ∞)`
  for every `x ≥ 0`.
* `Papers.«arxiv-2607.02698».polyP_sixTwenty_div_1987_decomp` and
  `Papers.«arxiv-2607.02698».polyP_sixTwenty_div_1987_pos`: explicit sum-of-squares and negative
  discriminant certificate proving `P_{620/1987}(x) > 0` for all `x : ℝ`.
* `Papers.«arxiv-2607.02698».isLeast_betaStar` and `Papers.«arxiv-2607.02698».betaStar_bounds`:
  closedness attainment `IsLeast admissibleBetaSet betaStar` and the two-sided enclosure
  `1 / 4 < betaStar ≤ 620 / 1987 < 0.3120282 < 5 / 16`.
* `Papers.«arxiv-2607.02698».mul_div_Delta_le_sq_comb`,
  `Papers.«arxiv-2607.02698».rational_bound_iff_polyP_nonneg`, and
  `Papers.«arxiv-2607.02698».step_bound_le_betaStar_mul_sq`: the harmonic-arithmetic convex
  combination inequality and rational-to-polynomial equivalence for the inductive step.

## Source correspondence

Corresponds to `arXiv:2607.02698v1` (`line_graph.tex`):
* `\label{section:clique_number_line_square}` (`line_graph.tex`, lines 200–248 & 346–380):
  `polyP`, `polyP_one_lt_zero`, `quarter_interval_polyP_nonneg_eq_empty`, `polyP_sub_polyP`,
  `polyP_lt_polyP`, `admissibleBetaSet`, `betaStar`, `isLeast_betaStar`, `sq_sub_harmonic_ident`,
  `mul_div_add_le_sq_comb`, `mul_div_Delta_le_sq_comb`, `rational_bound_iff_polyP_nonneg`,
  `step_bound_le_betaStar_mul_sq`.
* `\label{lemma:beta}` (`line_graph.tex`, lines 215–247): `polyP_sixTwenty_div_1987_decomp`,
  `quadratic_remainder_discriminant`, `polyP_sixTwenty_div_1987_pos`, `quarter_lt_betaStar`,
  `betaStar_le_620_div_1987`, `betaStar_bounds`.
-/

public section

namespace Papers.arxiv_2607_02698

/-! ### Quartic Polynomial Family `polyP` -/

/-- The quartic polynomial `P_β(x) = β x^4 + (2β - 1) x^3 + β^2 x^2 + β(2β - 1) x + β^2`. -/
def polyP (β x : ℝ) : ℝ :=
  β * x ^ 4 + (2 * β - 1) * x ^ 3 + β ^ 2 * x ^ 2 + β * (2 * β - 1) * x + β ^ 2

/-- Definitional expansion of `polyP β x`. -/
theorem polyP_def (β x : ℝ) :
    polyP β x = β * x ^ 4 + (2 * β - 1) * x ^ 3 + β ^ 2 * x ^ 2 + β * (2 * β - 1) * x + β ^ 2 := by
  unfold polyP
  rfl

/-- Rewriting alias for the explicit formula of `polyP β x`. -/
theorem polyP_eq (β x : ℝ) :
    polyP β x = β * x ^ 4 + (2 * β - 1) * x ^ 3 + β ^ 2 * x ^ 2 + β * (2 * β - 1) * x + β ^ 2 := by
  unfold polyP
  rfl

/-- Evaluation of `polyP β` at `x = 0`. -/
@[simp]
theorem polyP_zero (β : ℝ) : polyP β 0 = β ^ 2 := by
  rw [polyP_def]
  ring

/-- Evaluation of `polyP β` at `x = 1`. -/
@[simp]
theorem polyP_one (β : ℝ) : polyP β 1 = 4 * β ^ 2 + 2 * β - 1 := by
  rw [polyP_def]
  ring

/-- For `β ∈ [0, 1/4]`, evaluating `polyP β` at `x = 1` yields a strictly negative value. -/
theorem polyP_one_lt_zero {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) : polyP β 1 < 0 := by
  rw [polyP_one]
  nlinarith

/-- Membership form of `polyP β 1 < 0` on the closed interval `[0, 1/4]`. -/
theorem polyP_one_neg_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4)) : polyP β 1 < 0 :=
  polyP_one_lt_zero hβ.1 hβ.2

/-- No parameter `β ∈ [0, 1/4]` satisfies `polyP β x ≥ 0` for all `x ≥ 0`. -/
theorem quarter_interval_polyP_nonneg_eq_empty :
    {β ∈ Set.Icc (0 : ℝ) (1 / 4) | ∀ x : ℝ, 0 ≤ x → 0 ≤ polyP β x} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro β ⟨hβ, hnonneg⟩
  exact (polyP_one_neg_of_mem_Icc hβ).not_ge (hnonneg 1 zero_le_one)

/-- Exact factorization of the difference `polyP β' x - polyP β x`. -/
theorem polyP_sub_polyP (β' β x : ℝ) :
    polyP β' x - polyP β x =
      (β' - β) *
        (x ^ 4 + 2 * x ^ 3 + (β' + β) * x ^ 2 + (2 * β' + 2 * β - 1) * x + (β' + β)) := by
  rw [polyP_def, polyP_def]
  ring

/-- Strict monotonicity of `β ↦ polyP β x` on `[1/4, ∞)` for any `x ≥ 0`. -/
theorem polyP_lt_polyP {β β' x : ℝ} (h14 : 1 / 4 ≤ β) (hlt : β < β') (hx : 0 ≤ x) :
    polyP β x < polyP β' x := by
  refine sub_pos.mp ?_
  rw [polyP_sub_polyP]
  have hdiff : 0 < β' - β := sub_pos.mpr hlt
  have hsum : 0 < β' + β := by linarith
  have hlin : 0 ≤ 2 * β' + 2 * β - 1 := by linarith
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : 0 ≤ 2 * x ^ 3 := by positivity
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hquad : 0 ≤ (β' + β) * x ^ 2 := mul_nonneg hsum.le hx2
  have hlinx : 0 ≤ (2 * β' + 2 * β - 1) * x := mul_nonneg hlin hx
  have hfac :
      0 < x ^ 4 + 2 * x ^ 3 + (β' + β) * x ^ 2 + (2 * β' + 2 * β - 1) * x + (β' + β) := by
    linarith
  exact mul_pos hdiff hfac

/-- Monotonicity of `β ↦ polyP β x` on `[1/4, ∞)` for any `x ≥ 0`. -/
theorem polyP_le_polyP {β β' x : ℝ} (h14 : 1 / 4 ≤ β) (hle : β ≤ β') (hx : 0 ≤ x) :
    polyP β x ≤ polyP β' x := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (polyP_lt_polyP h14 hlt hx).le

/-- At `β = 1`, `polyP 1 x = x^4 + x^3 + x^2 + x + 1` is strictly positive for `x ≥ 0`. -/
theorem polyP_one_param_pos {x : ℝ} (hx : 0 ≤ x) : 0 < polyP 1 x := by
  rw [polyP_def]
  positivity

/-- At `β = 1`, `polyP 1 x` is nonnegative for all `x ≥ 0`. -/
theorem polyP_one_param_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ polyP 1 x :=
  (polyP_one_param_pos hx).le

/-- Continuity of `polyP` in its parameter `β` for fixed `x`. -/
theorem continuous_polyP_left (x : ℝ) : Continuous (fun β ↦ polyP β x) := by
  have h : (fun β ↦ polyP β x) =
      fun β ↦ β * x ^ 4 + (2 * β - 1) * x ^ 3 + β ^ 2 * x ^ 2 +
        β * (2 * β - 1) * x + β ^ 2 := by
    ext β
    exact polyP_def β x
  rw [h]
  fun_prop

/-- Continuity of `polyP β` as a polynomial function of `x`. -/
theorem continuous_polyP_right (β : ℝ) : Continuous (polyP β) := by
  have h : polyP β =
      fun x ↦ β * x ^ 4 + (2 * β - 1) * x ^ 3 + β ^ 2 * x ^ 2 +
        β * (2 * β - 1) * x + β ^ 2 := by
    ext x
    exact polyP_def β x
  rw [h]
  fun_prop

/-! ### Sum-of-Squares Certificate at `β = 620 / 1987` -/

/-- The explicit rational upper bound `620 / 1987` for `betaStar`. -/
noncomputable def betaBound : ℝ := 620 / 1987

/-- Definitional expansion of `betaBound`. -/
theorem betaBound_def : betaBound = 620 / 1987 := by
  unfold betaBound
  rfl

/-- Simplification of `betaBound` to `620 / 1987`. -/
@[simp]
theorem betaBound_eq : betaBound = 620 / 1987 := by
  unfold betaBound
  rfl

/-- Exact decomposition of `polyP (620 / 1987) x` into a scaled square plus a positive quadratic. -/
theorem polyP_sixTwenty_div_1987_decomp (x : ℝ) :
    polyP (620 / 1987) x =
      (620 / 1987 : ℝ) * (x ^ 2 - (747 / 1240 : ℝ) * x - (211 / 1000 : ℝ)) ^ 2 +
        (708654527125 * x ^ 2 - 1203303717450 * x + 510806838853) / 6119661950000 := by
  rw [polyP_def]
  ring

/-- Exact negative discriminant of the quadratic remainder in `polyP_sixTwenty_div_1987_decomp`. -/
theorem quadratic_remainder_discriminant :
    (-1203303717450 : ℤ) ^ 2 - 4 * 708654527125 * 510806838853 = -2478929365735048000 := by
  norm_num

/-- Strict positivity of `polyP (620 / 1987) x` for every real `x`. -/
theorem polyP_sixTwenty_div_1987_pos (x : ℝ) : 0 < polyP (620 / 1987) x := by
  rw [polyP_sixTwenty_div_1987_decomp]
  have hsq : 0 ≤ (620 / 1987 : ℝ) * (x ^ 2 - (747 / 1240 : ℝ) * x - (211 / 1000 : ℝ)) ^ 2 := by
    positivity
  have hquad_id :
      4 * 708654527125 * (708654527125 * x ^ 2 - 1203303717450 * x + 510806838853) =
        (1417309054250 * x - 1203303717450) ^ 2 + 2478929365735048000 := by
    ring
  have hquad_pos : 0 < 708654527125 * x ^ 2 - 1203303717450 * x + 510806838853 := by
    have h4 :
        0 < 4 * 708654527125 *
          (708654527125 * x ^ 2 - 1203303717450 * x + 510806838853) := by
      rw [hquad_id]
      positivity
    linarith
  have hrem_pos :
      0 < (708654527125 * x ^ 2 - 1203303717450 * x + 510806838853) / 6119661950000 := by
    positivity
  linarith

/-- Nonnegativity of `polyP (620 / 1987) x` for every real `x`. -/
theorem polyP_sixTwenty_div_1987_nonneg (x : ℝ) : 0 ≤ polyP (620 / 1987) x :=
  (polyP_sixTwenty_div_1987_pos x).le

/-! ### Optimal Threshold `betaStar` and Numerical Enclosure -/

/-- The closed set of parameters `β ∈ [0, 1]` for which `polyP β x ≥ 0` for all `x ≥ 0`. -/
def admissibleBetaSet : Set ℝ :=
  {β ∈ Set.Icc (0 : ℝ) 1 | ∀ x : ℝ, 0 ≤ x → 0 ≤ polyP β x}

/-- Definitional expansion of `admissibleBetaSet`. -/
theorem admissibleBetaSet_def :
    admissibleBetaSet = {β ∈ Set.Icc (0 : ℝ) 1 | ∀ x : ℝ, 0 ≤ x → 0 ≤ polyP β x} := by
  unfold admissibleBetaSet
  rfl

/-- Membership characterization for `admissibleBetaSet`. -/
@[simp]
theorem mem_admissibleBetaSet_iff {β : ℝ} :
    β ∈ admissibleBetaSet ↔ β ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ polyP β x := by
  rw [admissibleBetaSet_def]
  rfl

/-- The optimal threshold `β* := inf admissibleBetaSet`. -/
noncomputable def betaStar : ℝ := sInf admissibleBetaSet

/-- Definitional expansion of `betaStar`. -/
theorem betaStar_def : betaStar = sInf admissibleBetaSet := by
  unfold betaStar
  rfl

/-- Topological closedness of `admissibleBetaSet`. -/
theorem isClosed_admissibleBetaSet : IsClosed admissibleBetaSet := by
  have heq :
      admissibleBetaSet =
        Set.Icc (0 : ℝ) 1 ∩ ⋂ (x : ℝ) (_ : 0 ≤ x), {β : ℝ | 0 ≤ polyP β x} := by
    ext β
    simp [admissibleBetaSet_def]
  rw [heq]
  exact isClosed_Icc.inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (continuous_polyP_left x))

/-- The rational value `620 / 1987` belongs to `admissibleBetaSet`. -/
theorem sixTwenty_div_1987_mem_admissibleBetaSet : (620 / 1987 : ℝ) ∈ admissibleBetaSet := by
  rw [mem_admissibleBetaSet_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro x _
  exact polyP_sixTwenty_div_1987_nonneg x

/-- The upper endpoint `1` belongs to `admissibleBetaSet`. -/
theorem one_mem_admissibleBetaSet : (1 : ℝ) ∈ admissibleBetaSet := by
  rw [mem_admissibleBetaSet_iff]
  exact ⟨⟨zero_le_one, le_rfl⟩, fun _ hx ↦ polyP_one_param_nonneg hx⟩

/-- Nonemptiness of `admissibleBetaSet`. -/
theorem admissibleBetaSet_nonempty : admissibleBetaSet.Nonempty :=
  ⟨620 / 1987, sixTwenty_div_1987_mem_admissibleBetaSet⟩

/-- `admissibleBetaSet` is bounded below by `0`. -/
theorem bddBelow_admissibleBetaSet : BddBelow admissibleBetaSet :=
  ⟨0, fun _ hβ ↦ (mem_admissibleBetaSet_iff.mp hβ).1.1⟩

/-- `betaStar` belongs to `admissibleBetaSet` by closedness and boundedness below. -/
theorem betaStar_mem_admissibleBetaSet : betaStar ∈ admissibleBetaSet := by
  rw [betaStar_def]
  exact isClosed_admissibleBetaSet.csInf_mem admissibleBetaSet_nonempty bddBelow_admissibleBetaSet

/-- `betaStar` is the least element of `admissibleBetaSet`. -/
theorem isLeast_betaStar : IsLeast admissibleBetaSet betaStar := by
  refine ⟨betaStar_mem_admissibleBetaSet, fun _ hβ ↦ ?_⟩
  rw [betaStar_def]
  exact csInf_le bddBelow_admissibleBetaSet hβ

/-- Restricting `[0, 1]` to `[1/4, 1]` leaves `admissibleBetaSet` unchanged. -/
theorem admissibleBetaSet_eq_quarter_Icc :
    admissibleBetaSet = {β ∈ Set.Icc (1 / 4 : ℝ) 1 | ∀ x : ℝ, 0 ≤ x → 0 ≤ polyP β x} := by
  ext β
  simp only [mem_admissibleBetaSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, hP⟩
    refine ⟨⟨?_, h1⟩, hP⟩
    by_contra hlt
    push Not at hlt
    exact (polyP_one_lt_zero h0 hlt.le).not_ge (hP 1 zero_le_one)
  · rintro ⟨⟨h14, h1⟩, hP⟩
    exact ⟨⟨by linarith, h1⟩, hP⟩

/-- Nonnegativity of `polyP betaStar x` for all `x ≥ 0`. -/
theorem polyP_betaStar_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ polyP betaStar x :=
  betaStar_mem_admissibleBetaSet.2 x hx

/-- `betaStar` lies in `[0, 1]`. -/
theorem betaStar_mem_Icc : betaStar ∈ Set.Icc (0 : ℝ) 1 :=
  betaStar_mem_admissibleBetaSet.1

/-- Strict lower bound `1 / 4 < betaStar`. -/
theorem quarter_lt_betaStar : (1 / 4 : ℝ) < betaStar := by
  by_contra hle
  push Not at hle
  exact (polyP_one_lt_zero betaStar_mem_Icc.1 hle).not_ge (polyP_betaStar_nonneg zero_le_one)

/-- Strict positivity of `betaStar`. -/
theorem betaStar_pos : 0 < betaStar := by
  linarith [quarter_lt_betaStar]

/-- Nonnegativity of `betaStar`. -/
theorem betaStar_nonneg : 0 ≤ betaStar :=
  betaStar_pos.le

/-- Upper bound `betaStar ≤ 1`. -/
theorem betaStar_le_one : betaStar ≤ 1 :=
  betaStar_mem_Icc.2

/-- Upper bound `betaStar ≤ 620 / 1987` from the sum-of-squares certificate. -/
theorem betaStar_le_620_div_1987 : betaStar ≤ 620 / 1987 :=
  isLeast_betaStar.2 sixTwenty_div_1987_mem_admissibleBetaSet

/-- Exact rational comparison `620 / 1987 < 0.3120282`. -/
theorem div_620_1987_lt_decimal : (620 / 1987 : ℝ) < 3120282 / 10000000 := by
  norm_num

/-- Exact rational comparison `0.3120282 < 5 / 16`. -/
theorem decimal_lt_five_sixteenths : (3120282 / 10000000 : ℝ) < 5 / 16 := by
  norm_num

/-- Strict upper bound `betaStar < 5 / 16`. -/
theorem betaStar_lt_five_sixteenths : betaStar < 5 / 16 := by
  linarith [betaStar_le_620_div_1987, div_620_1987_lt_decimal, decimal_lt_five_sixteenths]

/-- Complete chain of numerical bounds `1/4 < betaStar ≤ 620/1987 < 0.3120282 < 5/16`. -/
theorem betaStar_bounds :
    (1 / 4 : ℝ) < betaStar ∧
      betaStar ≤ 620 / 1987 ∧
      (620 / 1987 : ℝ) < 3120282 / 10000000 ∧
      (3120282 / 10000000 : ℝ) < 5 / 16 :=
  ⟨quarter_lt_betaStar, betaStar_le_620_div_1987,
    div_620_1987_lt_decimal, decimal_lt_five_sixteenths⟩

/-- Exact characterization `admissibleBetaSet = Set.Icc betaStar 1` via monotonicity above `1/4`. -/
theorem admissibleBetaSet_eq_Icc_betaStar : admissibleBetaSet = Set.Icc betaStar 1 := by
  ext β
  simp only [Set.mem_Icc]
  constructor
  · intro hβ
    exact ⟨isLeast_betaStar.2 hβ, hβ.1.2⟩
  · rintro ⟨hge, hle1⟩
    have h14 : (1 / 4 : ℝ) ≤ betaStar := quarter_lt_betaStar.le
    refine ⟨⟨le_trans betaStar_nonneg hge, hle1⟩, ?_⟩
    intro x hx
    exact le_trans (polyP_betaStar_nonneg hx) (polyP_le_polyP h14 hge hx)

/-! ### Harmonic-AM Convex Combination and Rational-Function Equivalence -/

/-- Algebraic square identity underlying the weighted harmonic-arithmetic inequality. -/
theorem sq_sub_harmonic_ident {p q : ℝ} (hpq : p + q = 1) (h f : ℝ) :
    (p ^ 2 * h + q ^ 2 * f) * (h + f) - h * f = (p * h - q * f) ^ 2 := by
  have hq : q = 1 - p := by linarith
  rw [hq]
  ring

/-- Weighted harmonic-arithmetic bound `h * f / (h + f) ≤ p^2 * h + q^2 * f` for `p + q = 1`
and `h, f ≥ 0`, including `h + f = 0` via totalized division `0 / 0 = 0`. -/
theorem mul_div_add_le_sq_comb {p q h f : ℝ} (hpq : p + q = 1) (hh : 0 ≤ h) (hf : 0 ≤ f) :
    h * f / (h + f) ≤ p ^ 2 * h + q ^ 2 * f := by
  rcases (add_nonneg hh hf).eq_or_lt with hzero | hpos
  · have hh0 : h = 0 := by linarith
    have hf0 : f = 0 := by linarith
    simp [hh0, hf0]
  · rw [div_le_iff₀ hpos]
    have hid := sq_sub_harmonic_ident hpq h f
    have hsq : 0 ≤ (p * h - q * f) ^ 2 := sq_nonneg _
    linarith

/-- Degree-bounded harmonic-arithmetic estimate `h * f / Δ ≤ p^2 * h + q^2 * f` when
`0 ≤ h`, `0 ≤ f`, `h + f ≤ Δ`, `0 < Δ`, and `p + q = 1`. -/
theorem mul_div_Delta_le_sq_comb {Δ p q h f : ℝ} (hΔ : 0 < Δ) (hpq : p + q = 1)
    (hh : 0 ≤ h) (hf : 0 ≤ f) (hhf : h + f ≤ Δ) :
    h * f / Δ ≤ p ^ 2 * h + q ^ 2 * f := by
  rw [div_le_iff₀ hΔ]
  have hnonneg : 0 ≤ p ^ 2 * h + q ^ 2 * f := by positivity
  have hmul : (p ^ 2 * h + q ^ 2 * f) * (h + f) ≤ (p ^ 2 * h + q ^ 2 * f) * Δ :=
    mul_le_mul_of_nonneg_left hhf hnonneg
  have hid := sq_sub_harmonic_ident hpq h f
  have hsq : 0 ≤ (p * h - q * f) ^ 2 := sq_nonneg _
  linarith

/-- Optimal convex-weight identity `(B / (A + B))^2 * A + (A / (A + B))^2 * B = A * B / (A + B)`. -/
theorem opt_pq_comb {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (B / (A + B)) ^ 2 * A + (A / (A + B)) ^ 2 * B = A * B / (A + B) := by
  have hAB : A + B ≠ 0 := by linarith
  field_simp
  ring

/-- The optimal weights `p = B / (A + B)` and `q = A / (A + B)` sum to `1`. -/
theorem opt_pq_add_eq_one {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    B / (A + B) + A / (A + B) = 1 := by
  have hAB : A + B ≠ 0 := by linarith
  field_simp
  ring

/-- Equivalence between the normalized rational step inequality at `t ∈ (0, 1)` and
nonnegativity of `polyP β (t / (1 - t))`. -/
theorem rational_bound_iff_polyP_nonneg {β t : ℝ} (hβ : 0 < β) (ht0 : 0 < t) (ht1 : t < 1) :
    t * (1 - t) + β * t ^ 2 * (1 - t) ^ 2 / (t ^ 2 + β * (1 - t) ^ 2) ≤ β ↔
      0 ≤ polyP β (t / (1 - t)) := by
  have hu : 0 < 1 - t := sub_pos.mpr ht1
  have hu_ne : 1 - t ≠ 0 := hu.ne'
  have hu4 : 0 < (1 - t) ^ 4 := pow_pos hu 4
  have hden : 0 < t ^ 2 + β * (1 - t) ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos ht0 2) (mul_nonneg hβ.le (sq_nonneg (1 - t)))
  have hid :
      (t ^ 2 + β * (1 - t) ^ 2) * (β - t * (1 - t)) - β * t ^ 2 * (1 - t) ^ 2 =
        (1 - t) ^ 4 * polyP β (t / (1 - t)) := by
    rw [polyP_def]
    field_simp
    ring
  calc
    t * (1 - t) + β * t ^ 2 * (1 - t) ^ 2 / (t ^ 2 + β * (1 - t) ^ 2) ≤ β
      ↔ β * t ^ 2 * (1 - t) ^ 2 / (t ^ 2 + β * (1 - t) ^ 2) ≤ β - t * (1 - t) := by
          constructor <;> intro h <;> linarith
    _ ↔ β * t ^ 2 * (1 - t) ^ 2 ≤ (β - t * (1 - t)) * (t ^ 2 + β * (1 - t) ^ 2) :=
          div_le_iff₀ hden
    _ ↔ 0 ≤ (t ^ 2 + β * (1 - t) ^ 2) * (β - t * (1 - t)) - β * t ^ 2 * (1 - t) ^ 2 := by
          constructor <;> intro h <;> linarith
    _ ↔ 0 ≤ (1 - t) ^ 4 * polyP β (t / (1 - t)) := by rw [hid]
    _ ↔ 0 ≤ polyP β (t / (1 - t)) := mul_nonneg_iff_of_pos_left hu4

/-- Inductive step bound `Δ(σ - Δ) + Δ^2 β* (σ - Δ)^2 / (Δ^2 + β* (σ - Δ)^2) ≤ β* σ^2`
for `0 < Δ < σ`. -/
theorem step_bound_le_betaStar_mul_sq {Δ σ : ℝ} (hΔ : 0 < Δ) (hΔσ : Δ < σ) :
    Δ * (σ - Δ) + Δ ^ 2 * betaStar * (σ - Δ) ^ 2 / (Δ ^ 2 + betaStar * (σ - Δ) ^ 2) ≤
      betaStar * σ ^ 2 := by
  have hσ : 0 < σ := lt_trans hΔ hΔσ
  have hσ_ne : σ ≠ 0 := hσ.ne'
  set t : ℝ := Δ / σ
  have ht0 : 0 < t := div_pos hΔ hσ
  have ht1 : t < 1 := (div_lt_one hσ).mpr hΔσ
  have hu : 0 < 1 - t := sub_pos.mpr ht1
  have hP : 0 ≤ polyP betaStar (t / (1 - t)) :=
    polyP_betaStar_nonneg (div_nonneg ht0.le hu.le)
  have hrat :
      t * (1 - t) + betaStar * t ^ 2 * (1 - t) ^ 2 / (t ^ 2 + betaStar * (1 - t) ^ 2) ≤
        betaStar :=
    (rational_bound_iff_polyP_nonneg betaStar_pos ht0 ht1).mpr hP
  have hmul :
      (t * (1 - t) + betaStar * t ^ 2 * (1 - t) ^ 2 / (t ^ 2 + betaStar * (1 - t) ^ 2)) *
          σ ^ 2 ≤
        betaStar * σ ^ 2 :=
    mul_le_mul_of_nonneg_right hrat (sq_nonneg σ)
  have h1t : 1 - t = (σ - Δ) / σ := by
    dsimp [t]
    field_simp
  have hscale :
      (t * (1 - t) + betaStar * t ^ 2 * (1 - t) ^ 2 / (t ^ 2 + betaStar * (1 - t) ^ 2)) *
          σ ^ 2 =
        Δ * (σ - Δ) + Δ ^ 2 * betaStar * (σ - Δ) ^ 2 / (Δ ^ 2 + betaStar * (σ - Δ) ^ 2) := by
    have hterm1 : t * (1 - t) * σ ^ 2 = Δ * (σ - Δ) := by
      rw [h1t]
      dsimp [t]
      field_simp
    have hnum :
        betaStar * t ^ 2 * (1 - t) ^ 2 * σ ^ 2 =
          Δ ^ 2 * betaStar * (σ - Δ) ^ 2 / σ ^ 2 := by
      rw [h1t]
      dsimp [t]
      field_simp
    have hden_eq :
        t ^ 2 + betaStar * (1 - t) ^ 2 =
          (Δ ^ 2 + betaStar * (σ - Δ) ^ 2) / σ ^ 2 := by
      rw [h1t]
      dsimp [t]
      field_simp
    rw [add_mul, hterm1, div_mul_eq_mul_div, hnum, hden_eq,
      div_div_div_cancel_right₀ (pow_ne_zero 2 hσ_ne)]
  rwa [hscale] at hmul

/-- Non-strict boundary extension of `step_bound_le_betaStar_mul_sq` to `0 ≤ Δ ≤ σ`. -/
theorem step_bound_le_betaStar_mul_sq_of_le {Δ σ : ℝ} (hΔ : 0 ≤ Δ) (hΔσ : Δ ≤ σ) :
    Δ * (σ - Δ) + Δ ^ 2 * betaStar * (σ - Δ) ^ 2 / (Δ ^ 2 + betaStar * (σ - Δ) ^ 2) ≤
      betaStar * σ ^ 2 := by
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · have hβ : 0 ≤ betaStar := betaStar_nonneg
    simp only [zero_mul, sq (0 : ℝ), zero_add, zero_div]
    positivity
  · rcases hΔσ.eq_or_lt with rfl | hlt
    · have hβ : 0 ≤ betaStar := betaStar_nonneg
      simp only [sub_self, mul_zero, sq (0 : ℝ), add_zero, zero_div]
      positivity
    · exact step_bound_le_betaStar_mul_sq hΔ_pos hlt

end Papers.arxiv_2607_02698
