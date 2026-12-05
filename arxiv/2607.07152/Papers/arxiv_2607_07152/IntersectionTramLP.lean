module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tramway Intersection Linear Program and Spillback-Modified Conservation

This module formalizes the continuous-time tramway signalized intersection linear program and the
spillback-modified intersection conservation law from Sections 3.2 and 3.3 of Ning Xie, Lei Wei,
Nikola Bešinović, and Meng Wang, *Link-Based Multimodal Traffic Dynamics Model in Continuous-Time
Framework* (`arXiv:2607.07152v1`), under standard Lean axioms.

At a signalized multimodal intersection with finite incoming link index type `ι` and finite
outgoing link index type `κ`, cumulative tramway outflows `x : ι → ℝ` at link exits are governed by
upstream cumulative sending bounds, downstream cumulative receiving bounds, and time-integrated
turning proportions derived from scheduled binary turning indicators `e : ι → κ → ℝ → ℝ` and
downstream spillback indicators `ε : κ → ℝ → ℝ`.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `tramwayIntegratedRatio`: integrated turning proportion from incoming link `i` to outgoing link
  `j` over `[0, t]`, together with `tramwayIntegratedRatio_nonneg`,
  `sum_tramwayIntegratedRatio_le_one`, `sum_tramwayIntegratedRatio_eq_one`, and
  `sum_tramwayIntegratedRatio_eq_one_iff`.
* `tramwaySpillbackRatio` and `tramwaySpillbackRatioLiteral`: repaired and literal
  spillback-modified turning proportions over `[0, t]`, together with
  `tramwaySpillbackRatio_nonneg`, `sum_tramwaySpillbackRatio_le_one`,
  `sum_tramwaySpillbackRatio_eq_one`, and `tramwaySpillbackRatioLiteral_counterexample`.
* `TramwayLP`, `tramwayInflow`, `tramwayTotalFlow`, and `tramwayLPFeasible`: canonical tramway
  intersection linear program, induced downstream cumulative inflows, total cumulative outflow
  objective, and feasible polytope, along with constructors `TramwayLP.ofIntegratedRatio` and
  `TramwayLP.ofSpillbackRatio`.
* `zero_mem_tramwayLPFeasible`, `convex_tramwayLPFeasible`, `isClosed_tramwayLPFeasible`,
  `isCompact_tramwayLPFeasible`, and `exists_isMaxOn_tramwayLP`: nonemptiness, convexity,
  closedness, compactness, and attainment of maximum total cumulative outflow.
* `tramwayLP_conservation`, `exists_isMaxOn_tramwayLP_pareto`, and `exists_isMaxOn_tramwayLP_sum`:
  intersection flow conservation and simultaneous maximization of cumulative outflows, cumulative
  inflows, and their sum.
* `tramwaySingleBottleneckBound`, `tramwayLP_single_bottleneck`, `tramwayTwoByTwoLP`, and
  `tramwayLP_two_by_two_unique_max`: exact single-approach bottleneck closed form and
  non-degenerate two-approach merging/diverging intersection solution.

## Source correspondence

* : `tramwayTotalFlow`, `exists_isMaxOn_tramwayLP`,
  `exists_isMaxOn_tramwayLP_pareto`, `exists_isMaxOn_tramwayLP_sum`.
*  and :
  `TramwayLP`, `tramwayLPFeasible`, `zero_mem_tramwayLPFeasible`, `convex_tramwayLPFeasible`,
  `isClosed_tramwayLPFeasible`, `isCompact_tramwayLPFeasible`, `tramwayLP_single_bottleneck`,
  `tramwayLP_two_by_two_unique_max`.
* : `tramwayIntegratedRatio`,
  `tramwayIntegratedRatio_nonneg`, `sum_tramwayIntegratedRatio_le_one`,
  `sum_tramwayIntegratedRatio_eq_one`, `tramwayInflow`, `tramwayLP_conservation`,
  `TramwayLP.ofIntegratedRatio`.
* : `tramwaySpillbackRatio`,
  `tramwaySpillbackRatio_nonneg`, `sum_tramwaySpillbackRatio_le_one`,
  `sum_tramwaySpillbackRatio_eq_one`, `TramwayLP.ofSpillbackRatio`, `tramwaySpillbackRatioLiteral`,
  `tramwaySpillbackRatioLiteral_counterexample`.

## Formalization Notes

In `manuscript.tex` line 388, the second
summation in the denominator of the spillback-modified turning ratio is printed as
$\sum_{j'} \tilde{\varepsilon}_{j'}(t) e_{ij}^{[t]}$, with subscript $ij$ on $e^{[t]}$ instead of
the summation index $ij'$. Because that denominator then depends on the target outgoing link $j$,
the resulting ratios (`tramwaySpillbackRatioLiteral`) need not sum to $1$ across outgoing links even
for mutually exclusive binary turning schedules and binary spillback indicators with strictly
positive denominators (`tramwaySpillbackRatioLiteral_counterexample`). Replacing $e_{ij}^{[t]}$ by
$e_{ij'}^{[t]}$ in the denominator summation yields `tramwaySpillbackRatio`, which restores
nonnegativity, sub-unity row sums, and unit row sums whenever unblocked scheduled flow is positive
(`sum_tramwaySpillbackRatio_eq_one`).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2607_07152

/-! ### Integrated turning ratios without spillback -/

section IntegratedRatio

variable {ι κ : Type*} [Fintype κ]

/-- Integrated tramway turning proportion from incoming link `i` to outgoing link `j` over `[0, t]`,
equal to `(∫ τ in 0..t, e i j τ) / (∫ τ in 0..t, ∑ j', e i j' τ)` when `0 < ∫ τ in 0..t, e i j τ`
and `0` otherwise. -/
noncomputable def tramwayIntegratedRatio
    (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) : ℝ :=
  if 0 < ∫ τ in (0 : ℝ)..t, e i j τ then
    (∫ τ in (0 : ℝ)..t, e i j τ) / (∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ)
  else 0

/-- Definitional unfolding of `tramwayIntegratedRatio`. -/
theorem tramwayIntegratedRatio_def (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    tramwayIntegratedRatio e t i j =
      if 0 < ∫ τ in (0 : ℝ)..t, e i j τ then
        (∫ τ in (0 : ℝ)..t, e i j τ) / (∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ)
      else 0 :=
  rfl

/-- When the integrated turning indicator from `i` to `j` over `[0, t]` is strictly positive,
`tramwayIntegratedRatio` evaluates to the quotient of interval integrals. -/
theorem tramwayIntegratedRatio_of_pos {e : ι → κ → ℝ → ℝ} {t : ℝ} {i : ι} {j : κ}
    (h : 0 < ∫ τ in (0 : ℝ)..t, e i j τ) :
    tramwayIntegratedRatio e t i j =
      (∫ τ in (0 : ℝ)..t, e i j τ) / (∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ) :=
  ite_eq_left h

/-- When the integrated turning indicator from `i` to `j` over `[0, t]` is nonpositive,
`tramwayIntegratedRatio` evaluates to `0`. -/
theorem tramwayIntegratedRatio_of_nonpos {e : ι → κ → ℝ → ℝ} {t : ℝ} {i : ι} {j : κ}
    (h : ∫ τ in (0 : ℝ)..t, e i j τ ≤ 0) :
    tramwayIntegratedRatio e t i j = 0 :=
  ite_eq_right (not_lt_of_ge h)

@[simp, grind =]
theorem tramwayIntegratedRatio_zero_time (e : ι → κ → ℝ → ℝ) (i : ι) (j : κ) :
    tramwayIntegratedRatio e 0 i j = 0 := by simp [tramwayIntegratedRatio]

@[simp, grind =]
theorem tramwayIntegratedRatio_zero_indicator (t : ℝ) (i : ι) (j : κ) :
    tramwayIntegratedRatio (0 : ι → κ → ℝ → ℝ) t i j = 0 := by simp [tramwayIntegratedRatio]

/-- Whenever `0 ≤ ∫ τ in 0..t, e i j τ`, `tramwayIntegratedRatio` agrees with the unguarded ratio
`(∫ τ in 0..t, e i j τ) / (∫ τ in 0..t, ∑ j', e i j' τ)`. -/
theorem tramwayIntegratedRatio_eq_div_of_nonneg {e : ι → κ → ℝ → ℝ} {t : ℝ} {i : ι} {j : κ}
    (h : 0 ≤ ∫ τ in (0 : ℝ)..t, e i j τ) :
    tramwayIntegratedRatio e t i j =
      (∫ τ in (0 : ℝ)..t, e i j τ) / (∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ) := by
  rw [tramwayIntegratedRatio_def]
  split_ifs with hpos
  · rfl
  · simp [le_antisymm (le_of_not_gt hpos) h]

private lemma intervalIntegral_nonpos_of_nonpos_time {f : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0)
    (hnn : ∀ τ ∈ Set.uIcc 0 t, 0 ≤ f τ) :
    ∫ τ in (0 : ℝ)..t, f τ ≤ 0 := by
  rw [intervalIntegral.integral_symm]
  have hnonneg : 0 ≤ ∫ τ in t..(0 : ℝ), f τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ hnn τ (by rwa [Set.uIcc_of_ge ht])
  linarith

private lemma nonneg_time_of_intervalIntegral_pos {f : ℝ → ℝ} {t : ℝ}
    (hnn : ∀ τ ∈ Set.uIcc 0 t, 0 ≤ f τ) (hpos : 0 < ∫ τ in (0 : ℝ)..t, f τ) :
    0 ≤ t := by
  by_contra hlt
  linarith [intervalIntegral_nonpos_of_nonpos_time (le_of_not_ge hlt) hnn]

/-- Nonnegativity of `tramwayIntegratedRatio` whenever all turning indicators from incoming link `i`
are nonnegative on `Set.uIcc 0 t`. -/
theorem tramwayIntegratedRatio_nonneg (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ)
    (hnn : ∀ j', ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j' τ) :
    0 ≤ tramwayIntegratedRatio e t i j := by
  rw [tramwayIntegratedRatio_def]
  split_ifs with hpos
  · have ht : 0 ≤ t := nonneg_time_of_intervalIntegral_pos (hnn j) hpos
    have hden : 0 ≤ ∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦
        Finset.sum_nonneg fun j' _ ↦ hnn j' τ (by rwa [Set.uIcc_of_le ht])
    exact div_nonneg (le_of_lt hpos) hden
  · exact le_rfl

/-- For interval-integrable turning indicators that are nonnegative on `Set.uIcc 0 t`, the sum of
`tramwayIntegratedRatio e t i j` across all outgoing links `j` is at most `1`. -/
theorem sum_tramwayIntegratedRatio_le_one (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι)
    (hint : ∀ j, IntervalIntegrable (e i j) volume 0 t)
    (hnn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ) :
    ∑ j, tramwayIntegratedRatio e t i j ≤ 1 := by
  rcases le_or_gt 0 t with ht | ht
  · simp_rw [fun j ↦ tramwayIntegratedRatio_eq_div_of_nonneg <|
      intervalIntegral.integral_nonneg ht fun τ hτ ↦ hnn j τ (by rwa [Set.uIcc_of_le ht]),
      ← Finset.sum_div]
    rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hint j)]
    by_cases hD : (∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ) = 0 <;> simp [hD]
  · simp [fun j ↦ tramwayIntegratedRatio_of_nonpos
      (intervalIntegral_nonpos_of_nonpos_time (le_of_lt ht) (hnn j))]

/-- When all turning indicators from incoming link `i` are interval-integrable and nonnegative on
`Set.uIcc 0 t` with strictly positive integrated total turning activity, the integrated turning
proportions sum to `1` across outgoing links. -/
theorem sum_tramwayIntegratedRatio_eq_one (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι)
    (hint : ∀ j, IntervalIntegrable (e i j) volume 0 t)
    (hnn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ)
    (hpos : 0 < ∫ τ in (0 : ℝ)..t, ∑ j, e i j τ) :
    ∑ j, tramwayIntegratedRatio e t i j = 1 := by
  have ht : 0 ≤ t := nonneg_time_of_intervalIntegral_pos
    (fun τ hτ ↦ Finset.sum_nonneg fun j _ ↦ hnn j τ hτ) hpos
  simp_rw [fun j ↦ tramwayIntegratedRatio_eq_div_of_nonneg <|
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ hnn j τ (by rwa [Set.uIcc_of_le ht]),
    ← Finset.sum_div]
  rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hint j)]
  exact div_self (ne_of_gt hpos)

/-- For interval-integrable nonnegative turning indicators on `Set.uIcc 0 t`, the integrated
turning proportions sum to `1` if and only if the sum of integrated turning activities is strictly
positive. -/
theorem sum_tramwayIntegratedRatio_eq_one_iff (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι)
    (hint : ∀ j, IntervalIntegrable (e i j) volume 0 t)
    (hnn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ) :
    ∑ j, tramwayIntegratedRatio e t i j = 1 ↔ 0 < ∑ j, ∫ τ in (0 : ℝ)..t, e i j τ := by
  rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hint j)]
  refine ⟨fun hsum ↦ ?_, sum_tramwayIntegratedRatio_eq_one e t i hint hnn⟩
  rcases lt_or_ge t 0 with ht | ht
  · simp [fun j ↦ tramwayIntegratedRatio_of_nonpos
      (intervalIntegral_nonpos_of_nonpos_time (le_of_lt ht) (hnn j))] at hsum
  · have hge : 0 ≤ ∫ τ in (0 : ℝ)..t, ∑ j, e i j τ :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦
        Finset.sum_nonneg fun j _ ↦ hnn j τ (by rwa [Set.uIcc_of_le ht])
    rcases eq_or_lt_of_le hge with heq | hlt
    · exfalso
      have hterm : ∀ j, tramwayIntegratedRatio e t i j = 0 := fun j ↦ by
        rw [tramwayIntegratedRatio_eq_div_of_nonneg
          (intervalIntegral.integral_nonneg ht fun τ hτ ↦ hnn j τ (by rwa [Set.uIcc_of_le ht]))]
        simp [← heq]
      simp [hterm] at hsum
    · exact hlt

end IntegratedRatio

/-! ### Spillback-modified turning ratios and denominator-index counterexample -/

section SpillbackRatio

variable {ι κ : Type*} [Fintype κ]

/-- Repaired spillback-modified tramway turning proportion from incoming link `i` to outgoing link
`j` over `[0, t]`, subtracting spillback-blocked turns `ε j' τ * e i j' τ` with matching outgoing
link index `j'` across the denominator summation, and explicitly guarding positivity of both the
scheduled turning integral and the unblocked denominator integral. -/
noncomputable def tramwaySpillbackRatio
    (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) : ℝ :=
  if 0 < ∫ τ in (0 : ℝ)..t, e i j τ ∧
      0 < ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ) then
    (∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ)) /
      (∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ))
  else 0

/-- Uncorrected spillback-modified tramway turning ratio whose denominator summation subtracts
`∑ j', ε j' τ * e i j τ` using the fixed outer outgoing link index `j` rather than the
summation index `j'`. -/
noncomputable def tramwaySpillbackRatioLiteral
    (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) : ℝ :=
  if 0 < ∫ τ in (0 : ℝ)..t, e i j τ then
    (∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ)) /
      (∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j τ))
  else 0

/-- Definitional unfolding of `tramwaySpillbackRatio`. -/
theorem tramwaySpillbackRatio_def
    (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    tramwaySpillbackRatio e ε t i j =
      if 0 < ∫ τ in (0 : ℝ)..t, e i j τ ∧
          0 < ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ) then
        (∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ)) /
          (∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ))
      else 0 :=
  rfl

/-- Definitional unfolding of `tramwaySpillbackRatioLiteral`. -/
theorem tramwaySpillbackRatioLiteral_def
    (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    tramwaySpillbackRatioLiteral e ε t i j =
      if 0 < ∫ τ in (0 : ℝ)..t, e i j τ then
        (∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ)) /
          (∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j τ))
      else 0 :=
  rfl

/-- When both scheduled turning activity from `i` to `j` and total unblocked turning activity out
of `i` are strictly positive over `[0, t]`, `tramwaySpillbackRatio` equals the unblocked quotient.
-/
theorem tramwaySpillbackRatio_of_pos
    {e : ι → κ → ℝ → ℝ} {ε : κ → ℝ → ℝ} {t : ℝ} {i : ι} {j : κ}
    (he : 0 < ∫ τ in (0 : ℝ)..t, e i j τ)
    (hden : 0 < ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ)) :
    tramwaySpillbackRatio e ε t i j =
      (∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ)) /
        (∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ)) :=
  ite_eq_left ⟨he, hden⟩

/-- When total unblocked turning activity out of `i` over `[0, t]` is nonpositive (for example
when all turns out of `i` are blocked by spillback), `tramwaySpillbackRatio` evaluates to `0`
without dividing by zero. -/
theorem tramwaySpillbackRatio_of_denom_nonpos
    {e : ι → κ → ℝ → ℝ} {ε : κ → ℝ → ℝ} {t : ℝ} {i : ι} (j : κ)
    (hden : ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ) ≤ 0) :
    tramwaySpillbackRatio e ε t i j = 0 :=
  ite_eq_right fun h ↦ (not_lt_of_ge hden) h.2

/-- Under complete spillback (`ε ≡ 1`), `tramwaySpillbackRatio` vanishes identically. -/
@[simp, grind =]
theorem tramwaySpillbackRatio_all_blocked
    (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    tramwaySpillbackRatio e (fun _ _ ↦ 1) t i j = 0 := by
  apply tramwaySpillbackRatio_of_denom_nonpos
  simp

/-- At zero spillback (`ε = 0`), `tramwaySpillbackRatio` recovers `tramwayIntegratedRatio` for
interval-integrable nonnegative turning indicators on `Set.uIcc 0 t`. -/
theorem tramwaySpillbackRatio_zero_spillback
    (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ)
    (hint : ∀ j', IntervalIntegrable (e i j') volume 0 t)
    (hnn : ∀ j', ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j' τ) :
    tramwaySpillbackRatio e 0 t i j = tramwayIntegratedRatio e t i j := by
  rw [tramwaySpillbackRatio_def, tramwayIntegratedRatio_def]
  simp only [Pi.zero_apply, zero_mul, sub_zero, Finset.sum_const_zero]
  by_cases hpos : 0 < ∫ τ in (0 : ℝ)..t, e i j τ
  · have ht : 0 ≤ t := nonneg_time_of_intervalIntegral_pos (hnn j) hpos
    have hle : ∫ τ in (0 : ℝ)..t, e i j τ ≤ ∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ := by
      rw [intervalIntegral.integral_finsetSum (fun j' _ ↦ hint j')]
      exact Finset.single_le_sum
        (fun j' _ ↦ intervalIntegral.integral_nonneg ht fun τ hτ ↦
          hnn j' τ (by rwa [Set.uIcc_of_le ht]))
        (Finset.mem_univ j)
    have hden : 0 < ∫ τ in (0 : ℝ)..t, ∑ j', e i j' τ := hpos.trans_le hle
    simp [hpos, hden]
  · simp [hpos]

@[simp, grind =]
theorem tramwaySpillbackRatioLiteral_zero_spillback (e : ι → κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    tramwaySpillbackRatioLiteral e 0 t i j = tramwayIntegratedRatio e t i j := by
  simp [tramwaySpillbackRatioLiteral, tramwayIntegratedRatio]

@[simp, grind =]
theorem tramwaySpillbackRatio_zero_time (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (i : ι) (j : κ) :
    tramwaySpillbackRatio e ε 0 i j = 0 := by simp [tramwaySpillbackRatio]

@[simp, grind =]
theorem tramwaySpillbackRatioLiteral_zero_time (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (i : ι) (j : κ) :
    tramwaySpillbackRatioLiteral e ε 0 i j = 0 := by simp [tramwaySpillbackRatioLiteral]

private lemma unblocked_turn_nonneg {e ε : ℝ} (he : 0 ≤ e) (hε : ε ≤ 1) :
    0 ≤ e - ε * e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hε) he]

/-- Nonnegativity of `tramwaySpillbackRatio` when turning indicators are nonnegative and spillback
indicators do not exceed `1` on `Set.uIcc 0 t`. -/
theorem tramwaySpillbackRatio_nonneg
    (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ) (i : ι) (j : κ)
    (he : ∀ j', ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j' τ)
    (hε : ∀ j', ∀ τ ∈ Set.uIcc 0 t, ε j' τ ≤ 1) :
    0 ≤ tramwaySpillbackRatio e ε t i j := by
  rw [tramwaySpillbackRatio_def]
  split_ifs with hpos
  · have ht : 0 ≤ t := nonneg_time_of_intervalIntegral_pos (he j) hpos.1
    have hnum : 0 ≤ ∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ) :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦
        unblocked_turn_nonneg (he j τ (by rwa [Set.uIcc_of_le ht]))
          (hε j τ (by rwa [Set.uIcc_of_le ht]))
    exact div_nonneg hnum hpos.2.le
  · exact le_rfl

private lemma tramwaySpillbackRatio_eq_div_of_denom_pos
    {e : ι → κ → ℝ → ℝ} {ε : κ → ℝ → ℝ} {t : ℝ} {i : ι} (j : κ) (ht : 0 ≤ t)
    (he_int : IntervalIntegrable (e i j) volume 0 t)
    (hεe_int : IntervalIntegrable (fun τ ↦ ε j τ * e i j τ) volume 0 t)
    (he_nn : ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ)
    (hεnn : ∀ τ ∈ Set.uIcc 0 t, 0 ≤ ε j τ)
    (hεle : ∀ τ ∈ Set.uIcc 0 t, ε j τ ≤ 1)
    (hden : 0 < ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ)) :
    tramwaySpillbackRatio e ε t i j =
      (∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ)) /
        (∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ)) := by
  rw [tramwaySpillbackRatio_def]
  split_ifs with hpos
  · rfl
  · have hnot : ¬ 0 < ∫ τ in (0 : ℝ)..t, e i j τ := fun he_pos ↦ hpos ⟨he_pos, hden⟩
    have hle0 : ∫ τ in (0 : ℝ)..t, e i j τ ≤ 0 := le_of_not_gt hnot
    have hnum_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ) :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦
        unblocked_turn_nonneg (he_nn τ (by rwa [Set.uIcc_of_le ht]))
          (hεle τ (by rwa [Set.uIcc_of_le ht]))
    have hnum_le : ∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ) ≤
        ∫ τ in (0 : ℝ)..t, e i j τ := by
      refine intervalIntegral.integral_mono_on ht (he_int.sub hεe_int) he_int fun τ hτ ↦ ?_
      have hu : τ ∈ Set.uIcc 0 t := by rwa [Set.uIcc_of_le ht]
      linarith [mul_nonneg (hεnn τ hu) (he_nn τ hu)]
    have hnum_zero : ∫ τ in (0 : ℝ)..t, (e i j τ - ε j τ * e i j τ) = 0 :=
      le_antisymm (hnum_le.trans hle0) hnum_nn
    simp [hnum_zero]

/-- When turning and blocked-turn indicators are interval-integrable, turning indicators are
nonnegative, spillback indicators lie in `[0, 1]` on `Set.uIcc 0 t`, and total unblocked scheduled
turning flow is strictly positive, the repaired spillback turning proportions sum to `1`. -/
theorem sum_tramwaySpillbackRatio_eq_one
    (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ) (i : ι)
    (he_int : ∀ j, IntervalIntegrable (e i j) volume 0 t)
    (hεe_int : ∀ j, IntervalIntegrable (fun τ ↦ ε j τ * e i j τ) volume 0 t)
    (he_nn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ)
    (hεnn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ ε j τ)
    (hεle : ∀ j, ∀ τ ∈ Set.uIcc 0 t, ε j τ ≤ 1)
    (hpos : 0 < ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ)) :
    ∑ j, tramwaySpillbackRatio e ε t i j = 1 := by
  have hden_nn : ∀ τ ∈ Set.uIcc 0 t, 0 ≤ ∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ := fun τ hτ ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun j' _ ↦ unblocked_turn_nonneg (he_nn j' τ hτ) (hεle j' τ hτ)
  have ht : 0 ≤ t := nonneg_time_of_intervalIntegral_pos hden_nn hpos
  simp_rw [fun j ↦ tramwaySpillbackRatio_eq_div_of_denom_pos j ht
    (he_int j) (hεe_int j) (he_nn j) (hεnn j) (hεle j) hpos, ← Finset.sum_div]
  rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ (he_int j).sub (hεe_int j))]
  have hcongr : (∫ τ in (0 : ℝ)..t, ∑ j, (e i j τ - ε j τ * e i j τ)) =
      ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ) :=
    intervalIntegral.integral_congr fun _ _ ↦ Finset.sum_sub_distrib _ _
  rw [hcongr]
  exact div_self (ne_of_gt hpos)

/-- Under interval integrability, nonnegative turning indicators, and `[0, 1]`-valued spillback
indicators on `Set.uIcc 0 t`, the repaired spillback turning proportions sum to at most `1`. -/
theorem sum_tramwaySpillbackRatio_le_one
    (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ) (i : ι)
    (he_int : ∀ j, IntervalIntegrable (e i j) volume 0 t)
    (hεe_int : ∀ j, IntervalIntegrable (fun τ ↦ ε j τ * e i j τ) volume 0 t)
    (he_nn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ)
    (hεnn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ ε j τ)
    (hεle : ∀ j, ∀ τ ∈ Set.uIcc 0 t, ε j τ ≤ 1) :
    ∑ j, tramwaySpillbackRatio e ε t i j ≤ 1 := by
  by_cases hden : 0 < ∫ τ in (0 : ℝ)..t, (∑ j', e i j' τ - ∑ j', ε j' τ * e i j' τ)
  · exact (sum_tramwaySpillbackRatio_eq_one e ε t i he_int hεe_int he_nn hεnn hεle hden).le
  · simp [tramwaySpillbackRatio_of_denom_nonpos _ (le_of_not_gt hden)]

end SpillbackRatio

section SpillbackCounterexample

private noncomputable def stepSchedule (j : Fin 2) (τ : ℝ) : ℝ :=
  if j = 0 then (if τ ≤ 2 then 1 else 0) else (if τ ≤ 2 then 0 else 1)

private lemma intervalIntegrable_ite_le_two_zero_two (a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 2 then a else b) volume 0 2 :=
  (intervalIntegrable_const (μ := volume) (a := 0) (b := 2) (c := a)).congr fun _ hτ ↦ by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hτ; exact (ite_eq_left hτ.2).symm

private lemma intervalIntegrable_ite_le_two_two_three (a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 2 then a else b) volume 2 3 :=
  (intervalIntegrable_const (μ := volume) (a := 2) (b := 3) (c := b)).congr fun _ hτ ↦ by
    rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hτ
    exact (ite_eq_right (not_le_of_gt hτ.1)).symm

private lemma intervalIntegrable_ite_le_two_zero_three (a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ if τ ≤ 2 then a else b) volume 0 3 :=
  (intervalIntegrable_ite_le_two_zero_two a b).trans (intervalIntegrable_ite_le_two_two_three a b)

private lemma integral_ite_le_two_zero_three (a b : ℝ) :
    (∫ τ in (0 : ℝ)..3, (if τ ≤ 2 then a else b)) = 2 * a + b := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ite_le_two_zero_two a b) (intervalIntegrable_ite_le_two_two_three a b)]
  have h1 : (∫ τ in (0 : ℝ)..2, (if τ ≤ 2 then a else b)) = ∫ _ in (0 : ℝ)..2, a := by
    apply intervalIntegral.integral_congr_ae; filter_upwards with τ hτ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hτ; exact ite_eq_left hτ.2
  have h2 : (∫ τ in (2 : ℝ)..3, (if τ ≤ 2 then a else b)) = ∫ _ in (2 : ℝ)..3, b := by
    apply intervalIntegral.integral_congr_ae; filter_upwards with τ hτ
    rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hτ; exact ite_eq_right (not_le_of_gt hτ.1)
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

private lemma stepSchedule_zero : stepSchedule 0 = fun τ ↦ if τ ≤ 2 then (1 : ℝ) else 0 := by
  ext τ; simp [stepSchedule]

private lemma stepSchedule_one : stepSchedule 1 = fun τ ↦ if τ ≤ 2 then (0 : ℝ) else 1 := by
  ext τ; simp [stepSchedule]

private lemma intervalIntegrable_stepSchedule (j : Fin 2) :
    IntervalIntegrable (stepSchedule j) volume 0 3 := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [stepSchedule_zero]; exact intervalIntegrable_ite_le_two_zero_three 1 0
  · rw [Fin.eq_zero k, Fin.succ_zero_eq_one, stepSchedule_one]
    exact intervalIntegrable_ite_le_two_zero_three 0 1

/-- On `Fin 1` incoming link and `Fin 2` outgoing links, there exist mutually exclusive binary
turning indicators `e`, binary spillback indicators `ε`, and a positive horizon `t > 0` with
strictly positive scheduled turns and strictly positive denominators for which the repaired
`tramwaySpillbackRatio` sums to `1`, whereas `tramwaySpillbackRatioLiteral` sums to `2 ≠ 1`. -/
theorem tramwaySpillbackRatioLiteral_counterexample :
    ∃ (e : Fin 1 → Fin 2 → ℝ → ℝ) (ε : Fin 2 → ℝ → ℝ) (t : ℝ),
      0 < t ∧
      (∀ i j τ, e i j τ = 0 ∨ e i j τ = 1) ∧
      (∀ i τ, ∑ j, e i j τ = 1) ∧
      (∀ j τ, ε j τ = 0 ∨ ε j τ = 1) ∧
      (∀ i j, IntervalIntegrable (e i j) volume 0 t) ∧
      (∀ i j, IntervalIntegrable (fun τ ↦ ε j τ * e i j τ) volume 0 t) ∧
      (∀ i j, 0 < ∫ τ in (0 : ℝ)..t, e i j τ) ∧
      0 < ∫ τ in (0 : ℝ)..t, (∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 j' τ) ∧
      (∀ j, 0 < ∫ τ in (0 : ℝ)..t, (∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 j τ)) ∧
      ∑ j, tramwaySpillbackRatio e ε t 0 j = 1 ∧
      ∑ j, tramwaySpillbackRatioLiteral e ε t 0 j ≠ 1 := by
  let e : Fin 1 → Fin 2 → ℝ → ℝ := fun _ ↦ stepSchedule
  let ε : Fin 2 → ℝ → ℝ := fun j _ ↦ if j = 0 then 0 else 1
  have he0 : (∫ τ in (0 : ℝ)..3, e 0 0 τ) = 2 := by
    change (∫ τ in (0 : ℝ)..3, stepSchedule 0 τ) = 2
    rw [stepSchedule_zero, integral_ite_le_two_zero_three]; ring
  have he1 : (∫ τ in (0 : ℝ)..3, e 0 1 τ) = 1 := by
    change (∫ τ in (0 : ℝ)..3, stepSchedule 1 τ) = 1
    rw [stepSchedule_one, integral_ite_le_two_zero_three]; ring
  have hεe_int : ∀ j, IntervalIntegrable (fun τ ↦ ε j τ * e 0 j τ) volume 0 3 := fun j ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [show (fun τ ↦ ε 0 τ * e 0 0 τ) = fun _ ↦ (0 : ℝ) by ext τ; simp [ε]]
      exact intervalIntegrable_const
    · rw [Fin.eq_zero k, Fin.succ_zero_eq_one,
        show (fun τ ↦ ε 1 τ * e 0 1 τ) = fun τ ↦ if τ ≤ 2 then (0 : ℝ) else 1 by
          ext τ; simp [ε, e, stepSchedule]]
      exact intervalIntegrable_ite_le_two_zero_three 0 1
  have hrep : (∫ τ in (0 : ℝ)..3, (∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 j' τ)) = 2 := by
    rw [show (fun τ ↦ ∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 j' τ) =
        fun τ ↦ if τ ≤ 2 then (1 : ℝ) else 0 by
      ext τ; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h : τ ≤ 2 <;> simp [e, ε, stepSchedule, h], integral_ite_le_two_zero_three]; ring
  have hlit0 : (∫ τ in (0 : ℝ)..3, (∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 0 τ)) = 1 := by
    rw [show (fun τ ↦ ∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 0 τ) =
        fun τ ↦ if τ ≤ 2 then (0 : ℝ) else 1 by
      ext τ; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h : τ ≤ 2 <;> simp [e, ε, stepSchedule, h], integral_ite_le_two_zero_three]; ring
  have hlit1 : (∫ τ in (0 : ℝ)..3, (∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 1 τ)) = 2 := by
    rw [show (fun τ ↦ ∑ j', e 0 j' τ - ∑ j', ε j' τ * e 0 1 τ) =
        fun τ ↦ if τ ≤ 2 then (1 : ℝ) else 0 by
      ext τ; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h : τ ≤ 2 <;> simp [e, ε, stepSchedule, h], integral_ite_le_two_zero_three]; ring
  refine ⟨e, ε, 3, by norm_num, fun _ j τ ↦ ?_, fun _ τ ↦ ?_, fun j _ ↦ ?_,
    fun _ j ↦ intervalIntegrable_stepSchedule j, fun i j ↦ Fin.eq_zero i ▸ hεe_int j,
    fun i j ↦ ?_, by linarith, fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j <;> by_cases h : τ ≤ 2 <;> simp [e, stepSchedule, h]
  · rw [Fin.sum_univ_two]; by_cases h : τ ≤ 2 <;> simp [e, stepSchedule, h]
  · fin_cases j <;> simp [ε]
  · rw [Fin.eq_zero i]; refine Fin.cases (by linarith) (fun k ↦ ?_) j
    rw [Fin.eq_zero k, Fin.succ_zero_eq_one]; linarith
  · refine Fin.cases (by linarith) (fun k ↦ ?_) j
    rw [Fin.eq_zero k, Fin.succ_zero_eq_one]; linarith
  · refine sum_tramwaySpillbackRatio_eq_one e ε 3 0 (fun j ↦ intervalIntegrable_stepSchedule j)
      hεe_int (fun j τ _ ↦ ?_) (fun j _ _ ↦ by fin_cases j <;> simp [ε])
      (fun j _ _ ↦ by fin_cases j <;> simp [ε]) (by linarith)
    fin_cases j <;> by_cases h : τ ≤ 2 <;> simp [e, stepSchedule, h]
  · have hnum0 : (∫ τ in (0 : ℝ)..3, (e 0 0 τ - ε 0 τ * e 0 0 τ)) = 2 := by simpa [ε] using he0
    have hnum1 : (∫ τ in (0 : ℝ)..3, (e 0 1 τ - ε 1 τ * e 0 1 τ)) = 0 := by simp [ε]
    rw [Fin.sum_univ_two, tramwaySpillbackRatioLiteral_def, tramwaySpillbackRatioLiteral_def,
      ite_eq_left (by linarith : 0 < ∫ τ in (0 : ℝ)..3, e 0 0 τ),
      ite_eq_left (by linarith : 0 < ∫ τ in (0 : ℝ)..3, e 0 1 τ), hnum0, hlit0, hnum1]
    norm_num

end SpillbackCounterexample

/-! ### Tramway signalized intersection linear program -/

/-- Instantaneous tramway intersection linear program on finite incoming link index type `ι` and
finite outgoing link index type `κ`, consisting of nonnegative upstream cumulative sending bounds,
nonnegative downstream cumulative receiving bounds, and nonnegative turning proportions whose row
sums do not exceed `1`. -/
@[ext]
structure TramwayLP (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- Upstream cumulative sending bound for each incoming link. -/
  sendBound : ι → ℝ
  /-- Downstream cumulative receiving bound for each outgoing link. -/
  recvBound : κ → ℝ
  /-- Effective turning proportion from incoming link `i` to outgoing link `j`. -/
  turnRatio : ι → κ → ℝ
  /-- Upstream cumulative sending bounds are nonnegative. -/
  sendBound_nonneg : ∀ i, 0 ≤ sendBound i
  /-- Downstream cumulative receiving bounds are nonnegative. -/
  recvBound_nonneg : ∀ j, 0 ≤ recvBound j
  /-- Turning proportions are nonnegative. -/
  turnRatio_nonneg : ∀ i j, 0 ≤ turnRatio i j
  /-- Total turning proportion out of any incoming link `i` does not exceed `1`. -/
  sum_turnRatio_le_one : ∀ i, ∑ j, turnRatio i j ≤ 1

section TramwayLPAPI

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Canonical `TramwayLP` constructed from upstream cumulative sending bounds, downstream
cumulative receiving bounds, and interval-integrable nonnegative scheduled turning indicators
`e : ι → κ → ℝ → ℝ` at horizon `t`. -/
noncomputable def TramwayLP.ofIntegratedRatio
    (sendBound : ι → ℝ) (recvBound : κ → ℝ) (e : ι → κ → ℝ → ℝ) (t : ℝ)
    (hsend : ∀ i, 0 ≤ sendBound i) (hrecv : ∀ j, 0 ≤ recvBound j)
    (hint : ∀ i j, IntervalIntegrable (e i j) volume 0 t)
    (hnn : ∀ i j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ) : TramwayLP ι κ where
  sendBound := sendBound
  recvBound := recvBound
  turnRatio := tramwayIntegratedRatio e t
  sendBound_nonneg := hsend
  recvBound_nonneg := hrecv
  turnRatio_nonneg i j := tramwayIntegratedRatio_nonneg e t i j (hnn i)
  sum_turnRatio_le_one i := sum_tramwayIntegratedRatio_le_one e t i (hint i) (hnn i)

@[simp, grind =]
theorem TramwayLP.ofIntegratedRatio_sendBound
    {sendBound : ι → ℝ} {recvBound : κ → ℝ} {e : ι → κ → ℝ → ℝ} {t : ℝ}
    (hsend : ∀ i, 0 ≤ sendBound i) (hrecv : ∀ j, 0 ≤ recvBound j)
    (hint : ∀ i j, IntervalIntegrable (e i j) volume 0 t)
    (hnn : ∀ i j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ) :
    (TramwayLP.ofIntegratedRatio sendBound recvBound e t hsend hrecv hint hnn).sendBound =
      sendBound := rfl

@[simp, grind =]
theorem TramwayLP.ofIntegratedRatio_recvBound
    {sendBound : ι → ℝ} {recvBound : κ → ℝ} {e : ι → κ → ℝ → ℝ} {t : ℝ}
    (hsend : ∀ i, 0 ≤ sendBound i) (hrecv : ∀ j, 0 ≤ recvBound j)
    (hint : ∀ i j, IntervalIntegrable (e i j) volume 0 t)
    (hnn : ∀ i j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ) :
    (TramwayLP.ofIntegratedRatio sendBound recvBound e t hsend hrecv hint hnn).recvBound =
      recvBound := rfl

@[simp, grind =]
theorem TramwayLP.ofIntegratedRatio_turnRatio
    {sendBound : ι → ℝ} {recvBound : κ → ℝ} {e : ι → κ → ℝ → ℝ} {t : ℝ}
    (hsend : ∀ i, 0 ≤ sendBound i) (hrecv : ∀ j, 0 ≤ recvBound j)
    (hint : ∀ i j, IntervalIntegrable (e i j) volume 0 t)
    (hnn : ∀ i j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ) :
    (TramwayLP.ofIntegratedRatio sendBound recvBound e t hsend hrecv hint hnn).turnRatio =
      tramwayIntegratedRatio e t := rfl

/-- Canonical `TramwayLP` constructed from upstream sending bounds, downstream receiving bounds,
scheduled turning indicators `e`, and `[0, 1]`-valued spillback indicators `ε` via the repaired
spillback turning ratio `tramwaySpillbackRatio`. -/
noncomputable def TramwayLP.ofSpillbackRatio
    (sendBound : ι → ℝ) (recvBound : κ → ℝ) (e : ι → κ → ℝ → ℝ) (ε : κ → ℝ → ℝ) (t : ℝ)
    (hsend : ∀ i, 0 ≤ sendBound i) (hrecv : ∀ j, 0 ≤ recvBound j)
    (he_int : ∀ i j, IntervalIntegrable (e i j) volume 0 t)
    (hεe_int : ∀ i j, IntervalIntegrable (fun τ ↦ ε j τ * e i j τ) volume 0 t)
    (he_nn : ∀ i j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ)
    (hεnn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ ε j τ)
    (hεle : ∀ j, ∀ τ ∈ Set.uIcc 0 t, ε j τ ≤ 1) : TramwayLP ι κ where
  sendBound := sendBound
  recvBound := recvBound
  turnRatio := tramwaySpillbackRatio e ε t
  sendBound_nonneg := hsend
  recvBound_nonneg := hrecv
  turnRatio_nonneg i j := tramwaySpillbackRatio_nonneg e ε t i j (he_nn i) hεle
  sum_turnRatio_le_one i :=
    sum_tramwaySpillbackRatio_le_one e ε t i (he_int i) (hεe_int i) (he_nn i) hεnn hεle

@[simp, grind =]
theorem TramwayLP.ofSpillbackRatio_turnRatio
    {sendBound : ι → ℝ} {recvBound : κ → ℝ} {e : ι → κ → ℝ → ℝ} {ε : κ → ℝ → ℝ} {t : ℝ}
    (hsend : ∀ i, 0 ≤ sendBound i) (hrecv : ∀ j, 0 ≤ recvBound j)
    (he_int : ∀ i j, IntervalIntegrable (e i j) volume 0 t)
    (hεe_int : ∀ i j, IntervalIntegrable (fun τ ↦ ε j τ * e i j τ) volume 0 t)
    (he_nn : ∀ i j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ e i j τ)
    (hεnn : ∀ j, ∀ τ ∈ Set.uIcc 0 t, 0 ≤ ε j τ)
    (hεle : ∀ j, ∀ τ ∈ Set.uIcc 0 t, ε j τ ≤ 1) :
    (TramwayLP.ofSpillbackRatio sendBound recvBound e ε t
      hsend hrecv he_int hεe_int he_nn hεnn hεle).turnRatio =
      tramwaySpillbackRatio e ε t := rfl

/-- Cumulative tramway inflow entering outgoing link `j` induced by incoming cumulative outflows
`x : ι → ℝ` under turning proportions `P.turnRatio`. -/
def tramwayInflow (P : TramwayLP ι κ) (x : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, P.turnRatio i j * x i

/-- Definitional unfolding of `tramwayInflow`. -/
theorem tramwayInflow_def (P : TramwayLP ι κ) (x : ι → ℝ) (j : κ) :
    tramwayInflow P x j = ∑ i, P.turnRatio i j * x i := rfl

@[simp, grind =]
theorem tramwayInflow_zero (P : TramwayLP ι κ) (j : κ) :
    tramwayInflow P 0 j = 0 := by simp [tramwayInflow]

@[simp, grind =]
theorem tramwayInflow_add (P : TramwayLP ι κ) (x y : ι → ℝ) (j : κ) :
    tramwayInflow P (x + y) j = tramwayInflow P x j + tramwayInflow P y j := by
  simp [tramwayInflow, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem tramwayInflow_smul (P : TramwayLP ι κ) (c : ℝ) (x : ι → ℝ) (j : κ) :
    tramwayInflow P (c • x) j = c * tramwayInflow P x j := by
  simp only [tramwayInflow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegative incoming cumulative outflows induce nonnegative cumulative inflows on every
outgoing link. -/
theorem tramwayInflow_nonneg (P : TramwayLP ι κ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (j : κ) :
    0 ≤ tramwayInflow P x j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.turnRatio_nonneg i j) (hx i)

/-- Monotonicity of `tramwayInflow` with respect to pointwise order on incoming outflows. -/
theorem tramwayInflow_mono (P : TramwayLP ι κ) {x y : ι → ℝ} (hxy : ∀ i, x i ≤ y i) (j : κ) :
    tramwayInflow P x j ≤ tramwayInflow P y j :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (P.turnRatio_nonneg i j)

/-- Continuity of `tramwayInflow P · j` as a linear functional of `x : ι → ℝ`. -/
theorem continuous_tramwayInflow (P : TramwayLP ι κ) (j : κ) :
    Continuous fun x : ι → ℝ ↦ tramwayInflow P x j :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

end TramwayLPAPI

section TotalFlow

variable {ι : Type*} [Fintype ι]

/-- Total cumulative tramway outflow across all incoming links at the intersection. -/
def tramwayTotalFlow (x : ι → ℝ) : ℝ := ∑ i, x i

/-- Definitional unfolding of `tramwayTotalFlow`. -/
theorem tramwayTotalFlow_def (x : ι → ℝ) : tramwayTotalFlow x = ∑ i, x i := rfl

@[simp, grind =]
theorem tramwayTotalFlow_zero : tramwayTotalFlow (0 : ι → ℝ) = 0 := by simp [tramwayTotalFlow]

@[simp, grind =]
theorem tramwayTotalFlow_add (x y : ι → ℝ) :
    tramwayTotalFlow (x + y) = tramwayTotalFlow x + tramwayTotalFlow y := by
  simp [tramwayTotalFlow, Finset.sum_add_distrib]

@[simp, grind =]
theorem tramwayTotalFlow_smul (c : ℝ) (x : ι → ℝ) :
    tramwayTotalFlow (c • x) = c * tramwayTotalFlow x := by simp [tramwayTotalFlow, Finset.mul_sum]

/-- Continuity of `tramwayTotalFlow` on `ι → ℝ`. -/
theorem continuous_tramwayTotalFlow : Continuous (tramwayTotalFlow : (ι → ℝ) → ℝ) :=
  continuous_finsetSum _ fun i _ ↦ continuous_apply i

end TotalFlow

section TramwayLPFeasible

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For any nonnegative cumulative outflow profile `x`, total downstream cumulative inflow never
exceeds total upstream cumulative outflow. -/
theorem sum_tramwayInflow_le_totalFlow (P : TramwayLP ι κ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ j, tramwayInflow P x j ≤ tramwayTotalFlow x := by
  simp only [tramwayInflow, tramwayTotalFlow]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (hx i) (P.sum_turnRatio_le_one i)

/-- Feasible cumulative outflow polytope of a tramway signalized intersection linear program,
consisting of nonnegative outflows `x : ι → ℝ` bounded above by `P.sendBound` whose induced
downstream inflows `tramwayInflow P x` are bounded above by `P.recvBound`. -/
def tramwayLPFeasible (P : TramwayLP ι κ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ P.sendBound i) ∧ ∀ j, tramwayInflow P x j ≤ P.recvBound j}

/-- Definitional unfolding of `tramwayLPFeasible`. -/
theorem tramwayLPFeasible_def (P : TramwayLP ι κ) :
    tramwayLPFeasible P =
      {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ P.sendBound i) ∧
        ∀ j, tramwayInflow P x j ≤ P.recvBound j} :=
  rfl

@[simp, grind =]
theorem mem_tramwayLPFeasible_iff {P : TramwayLP ι κ} {x : ι → ℝ} :
    x ∈ tramwayLPFeasible P ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ P.sendBound i) ∧
        ∀ j, tramwayInflow P x j ≤ P.recvBound j :=
  Iff.rfl

/-- The zero cumulative outflow vector belongs to `tramwayLPFeasible P`. -/
theorem zero_mem_tramwayLPFeasible (P : TramwayLP ι κ) :
    (0 : ι → ℝ) ∈ tramwayLPFeasible P := by
  refine ⟨fun _ ↦ le_rfl, P.sendBound_nonneg, fun j ↦ ?_⟩
  rw [tramwayInflow_zero]
  exact P.recvBound_nonneg j

/-- Nonemptiness of the feasible set `tramwayLPFeasible P`. -/
theorem tramwayLPFeasible_nonempty (P : TramwayLP ι κ) :
    (tramwayLPFeasible P).Nonempty :=
  ⟨0, zero_mem_tramwayLPFeasible P⟩

/-- Convexity of the feasible polytope `tramwayLPFeasible P`. -/
theorem convex_tramwayLPFeasible (P : TramwayLP ι κ) :
    Convex ℝ (tramwayLPFeasible P) := by
  intro x hx y hy a b ha hb hab
  rw [mem_tramwayLPFeasible_iff] at hx hy ⊢
  have hcomb : ∀ u v c : ℝ, u ≤ c → v ≤ c → a * u + b * v ≤ c := fun u v c hu hv ↦ by
    calc a * u + b * v ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
    fun i ↦ hcomb _ _ _ (hx.2.1 i) (hy.2.1 i), fun j ↦ ?_⟩
  rw [tramwayInflow_add, tramwayInflow_smul, tramwayInflow_smul]
  exact hcomb _ _ _ (hx.2.2 j) (hy.2.2 j)

/-- Closedness of the feasible polytope `tramwayLPFeasible P` in the product topology on `ι → ℝ`. -/
theorem isClosed_tramwayLPFeasible (P : TramwayLP ι κ) : IsClosed (tramwayLPFeasible P) := by
  rw [show tramwayLPFeasible P = (⋂ i, {x : ι → ℝ | 0 ≤ x i}) ∩
      ((⋂ i, {x : ι → ℝ | x i ≤ P.sendBound i}) ∩
        ⋂ j, {x : ι → ℝ | tramwayInflow P x j ≤ P.recvBound j}) by ext x; simp [tramwayLPFeasible]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    ((isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_le (continuous_tramwayInflow P j) continuous_const))

/-- Compactness of the feasible polytope `tramwayLPFeasible P`. -/
theorem isCompact_tramwayLPFeasible (P : TramwayLP ι κ) : IsCompact (tramwayLPFeasible P) :=
  (isCompact_univ_pi fun i ↦ isCompact_Icc (a := 0) (b := P.sendBound i)).of_isClosed_subset
    (isClosed_tramwayLPFeasible P) fun _ hx i _ ↦ ⟨hx.1 i, hx.2.1 i⟩

/-- Every tramway intersection linear program attains its maximum total cumulative outflow on
`tramwayLPFeasible P`. -/
theorem exists_isMaxOn_tramwayLP (P : TramwayLP ι κ) :
    ∃ x ∈ tramwayLPFeasible P, IsMaxOn tramwayTotalFlow (tramwayLPFeasible P) x :=
  (isCompact_tramwayLPFeasible P).exists_isMaxOn (tramwayLPFeasible_nonempty P)
    continuous_tramwayTotalFlow.continuousOn

/-- Intersection flow conservation: when the turning proportions out of every incoming link sum to
`1`, total cumulative inflow across all outgoing links equals total cumulative outflow across all
incoming links. -/
theorem tramwayLP_conservation (P : TramwayLP ι κ)
    (hcons : ∀ i, ∑ j, P.turnRatio i j = 1) (x : ι → ℝ) :
    ∑ j, tramwayInflow P x j = ∑ i, x i := by
  simp only [tramwayInflow]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hcons i, one_mul]

/-- Every tramway intersection linear program attains a maximum of the combined cumulative outflow
and cumulative inflow objective `∑ i, x i + ∑ j, tramwayInflow P x j` on `tramwayLPFeasible P`. -/
theorem exists_isMaxOn_tramwayLP_sum (P : TramwayLP ι κ) :
    ∃ x ∈ tramwayLPFeasible P,
      IsMaxOn (fun y ↦ ∑ i, y i + ∑ j, tramwayInflow P y j) (tramwayLPFeasible P) x :=
  (isCompact_tramwayLPFeasible P).exists_isMaxOn (tramwayLPFeasible_nonempty P)
    ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).add
      (continuous_finsetSum _ fun j _ ↦ continuous_tramwayInflow P j)).continuousOn

/-- Under unit row-sum turning proportions (`∀ i, ∑ j, P.turnRatio i j = 1`), there exists a
feasible cumulative outflow profile that simultaneously maximizes total upstream cumulative outflow
`tramwayTotalFlow`, total downstream cumulative inflow `∑ j, tramwayInflow P · j`, and their sum
`∑ i, x i + ∑ j, tramwayInflow P x j` on `tramwayLPFeasible P`. -/
theorem exists_isMaxOn_tramwayLP_pareto (P : TramwayLP ι κ)
    (hcons : ∀ i, ∑ j, P.turnRatio i j = 1) :
    ∃ x ∈ tramwayLPFeasible P,
      IsMaxOn tramwayTotalFlow (tramwayLPFeasible P) x ∧
      IsMaxOn (fun y ↦ ∑ j, tramwayInflow P y j) (tramwayLPFeasible P) x ∧
      IsMaxOn (fun y ↦ ∑ i, y i + ∑ j, tramwayInflow P y j) (tramwayLPFeasible P) x := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_tramwayLP P
  refine ⟨x, hx, hmax, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · change ∑ j, tramwayInflow P y j ≤ ∑ j, tramwayInflow P x j
    rw [tramwayLP_conservation P hcons y, tramwayLP_conservation P hcons x]; exact hmax hy
  · change ∑ i, y i + ∑ j, tramwayInflow P y j ≤ ∑ i, x i + ∑ j, tramwayInflow P x j
    rw [tramwayLP_conservation P hcons y, tramwayLP_conservation P hcons x]
    have hle : tramwayTotalFlow y ≤ tramwayTotalFlow x := hmax hy
    simp only [tramwayTotalFlow] at hle; linarith

end TramwayLPFeasible

/-! ### Single-approach bottleneck closed form and two-approach intersection example -/

section SingleBottleneck

variable {κ : Type*} [Fintype κ]

/-- Effective upper bound on the cumulative outflow of a single incoming tramway approach `Fin 1`,
given by the minimum of `P.sendBound 0` and all active downstream supply-to-turn ratios
`P.recvBound j / P.turnRatio 0 j` with `0 < P.turnRatio 0 j`. -/
noncomputable def tramwaySingleBottleneckBound (P : TramwayLP (Fin 1) κ) : ℝ :=
  sInf (insert (P.sendBound 0)
    ((fun j ↦ P.recvBound j / P.turnRatio 0 j) '' {j : κ | 0 < P.turnRatio 0 j}))

/-- Definitional unfolding of `tramwaySingleBottleneckBound`. -/
theorem tramwaySingleBottleneckBound_def (P : TramwayLP (Fin 1) κ) :
    tramwaySingleBottleneckBound P =
      sInf (insert (P.sendBound 0)
        ((fun j ↦ P.recvBound j / P.turnRatio 0 j) '' {j : κ | 0 < P.turnRatio 0 j})) := rfl

private lemma bddBelow_singleBottleneckSet (P : TramwayLP (Fin 1) κ) :
    BddBelow (insert (P.sendBound 0)
      ((fun j ↦ P.recvBound j / P.turnRatio 0 j) '' {j : κ | 0 < P.turnRatio 0 j})) := by
  refine ⟨0, ?_⟩; rintro r (rfl | ⟨j, hj, rfl⟩)
  · exact P.sendBound_nonneg 0
  · exact div_nonneg (P.recvBound_nonneg j) (le_of_lt hj)

/-- Nonnegativity of `tramwaySingleBottleneckBound P`. -/
theorem tramwaySingleBottleneckBound_nonneg (P : TramwayLP (Fin 1) κ) :
    0 ≤ tramwaySingleBottleneckBound P := by
  rw [tramwaySingleBottleneckBound_def]; apply le_csInf (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨j, hj, rfl⟩)
  · exact P.sendBound_nonneg 0
  · exact div_nonneg (P.recvBound_nonneg j) (le_of_lt hj)

/-- `tramwaySingleBottleneckBound P` never exceeds the upstream sending bound `P.sendBound 0`. -/
theorem tramwaySingleBottleneckBound_le_sendBound (P : TramwayLP (Fin 1) κ) :
    tramwaySingleBottleneckBound P ≤ P.sendBound 0 :=
  csInf_le (bddBelow_singleBottleneckSet P) (Set.mem_insert _ _)

/-- For every outgoing link `j` with `0 < P.turnRatio 0 j`, `tramwaySingleBottleneckBound P` is at
most `P.recvBound j / P.turnRatio 0 j`. -/
theorem tramwaySingleBottleneckBound_le_div (P : TramwayLP (Fin 1) κ) {j : κ}
    (hj : 0 < P.turnRatio 0 j) :
    tramwaySingleBottleneckBound P ≤ P.recvBound j / P.turnRatio 0 j :=
  csInf_le (bddBelow_singleBottleneckSet P) (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)

/-- Exact characterization of feasible cumulative outflows for a single incoming tramway approach:
`x` is feasible if and only if `0 ≤ x 0 ≤ tramwaySingleBottleneckBound P`. -/
theorem mem_tramwayLPFeasible_fin_one_iff (P : TramwayLP (Fin 1) κ) (x : Fin 1 → ℝ) :
    x ∈ tramwayLPFeasible P ↔ 0 ≤ x 0 ∧ x 0 ≤ tramwaySingleBottleneckBound P := by
  refine ⟨fun hx ↦ ⟨hx.1 0, le_csInf (Set.insert_nonempty _ _) ?_⟩, ?_⟩
  · rintro r (rfl | ⟨j, hj, rfl⟩)
    · exact hx.2.1 0
    · exact (le_div_iff₀' hj).mpr (by simpa [tramwayInflow] using hx.2.2 j)
  · rintro ⟨hx0, hle⟩
    refine ⟨fun i ↦ Fin.eq_zero i ▸ hx0,
      fun i ↦ Fin.eq_zero i ▸ hle.trans (tramwaySingleBottleneckBound_le_sendBound P), fun j ↦ ?_⟩
    simp only [tramwayInflow, Fintype.sum_unique, Fin.default_eq_zero]
    rcases eq_or_lt_of_le (P.turnRatio_nonneg 0 j) with hzero | hj
    · rw [← hzero, zero_mul]; exact P.recvBound_nonneg j
    · exact (le_div_iff₀' hj).mp (hle.trans (tramwaySingleBottleneckBound_le_div P hj))

/-- Closed-form solution of the tramway intersection linear program for a single incoming link
`Fin 1`: the constant vector `Function.const (Fin 1) (tramwaySingleBottleneckBound P)` is the
unique feasible maximizer of `tramwayTotalFlow`, achieving total flow
`tramwaySingleBottleneckBound P`. -/
theorem tramwayLP_single_bottleneck (P : TramwayLP (Fin 1) κ) :
    Function.const (Fin 1) (tramwaySingleBottleneckBound P) ∈ tramwayLPFeasible P ∧
      IsMaxOn tramwayTotalFlow (tramwayLPFeasible P)
        (Function.const (Fin 1) (tramwaySingleBottleneckBound P)) ∧
      tramwayTotalFlow (Function.const (Fin 1) (tramwaySingleBottleneckBound P)) =
        tramwaySingleBottleneckBound P ∧
      ∀ x ∈ tramwayLPFeasible P,
        IsMaxOn tramwayTotalFlow (tramwayLPFeasible P) x →
          x = Function.const (Fin 1) (tramwaySingleBottleneckBound P) := by
  have hmem : Function.const (Fin 1) (tramwaySingleBottleneckBound P) ∈ tramwayLPFeasible P :=
    (mem_tramwayLPFeasible_fin_one_iff P _).mpr ⟨tramwaySingleBottleneckBound_nonneg P, le_rfl⟩
  have hval : ∀ y : Fin 1 → ℝ, tramwayTotalFlow y = y 0 := fun y ↦ by simp [tramwayTotalFlow]
  refine ⟨hmem, fun y hy ↦ ?_, hval _, fun x hx hmax ↦ ?_⟩
  · change tramwayTotalFlow y ≤
      tramwayTotalFlow (Function.const (Fin 1) (tramwaySingleBottleneckBound P))
    rw [hval, hval]; exact ((mem_tramwayLPFeasible_fin_one_iff P y).mp hy).2
  · have hxle : x 0 ≤ tramwaySingleBottleneckBound P :=
      ((mem_tramwayLPFeasible_fin_one_iff P x).mp hx).2
    have hm : tramwayTotalFlow (Function.const (Fin 1) (tramwaySingleBottleneckBound P)) ≤
        tramwayTotalFlow x := hmax hmem
    rw [hval, hval] at hm
    ext i; rw [Fin.eq_zero i]; exact le_antisymm hxle hm

/-- When `[Nonempty κ]` and every outgoing link has positive turn share `0 < P.turnRatio 0 j`,
`tramwaySingleBottleneckBound P` equals the minimum of `P.sendBound 0` and the finite infimum of
`P.recvBound j / P.turnRatio 0 j` over `Finset.univ`. -/
theorem tramwaySingleBottleneckBound_eq_min_inf' [Nonempty κ] (P : TramwayLP (Fin 1) κ)
    (hpos : ∀ j, 0 < P.turnRatio 0 j) :
    tramwaySingleBottleneckBound P =
      min (P.sendBound 0)
        (Finset.univ.inf' Finset.univ_nonempty fun j ↦ P.recvBound j / P.turnRatio 0 j) := by
  refine le_antisymm (le_min (tramwaySingleBottleneckBound_le_sendBound P)
    ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ tramwaySingleBottleneckBound_le_div P (hpos j))) ?_
  rw [tramwaySingleBottleneckBound_def]
  apply le_csInf (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨j, _, rfl⟩)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))

end SingleBottleneck

section TwoByTwoExample

/-- Non-degenerate two-incoming, two-outgoing (`Fin 2 → Fin 2`) tramway signalized intersection
linear program with asymmetric strictly positive diverging/merging turn matrix
`((1/2, 1/2), (3/4, 1/4))`, upstream sending bounds `(4, 4)`, and downstream receiving bounds
`(4, 2)`. -/
noncomputable def tramwayTwoByTwoLP : TramwayLP (Fin 2) (Fin 2) where
  sendBound := fun _ ↦ 4
  recvBound := fun j ↦ if j = 0 then 4 else 2
  turnRatio := fun i j ↦
    if i = 0 then (1 / 2 : ℝ) else if j = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  sendBound_nonneg _ := by norm_num
  recvBound_nonneg j := by fin_cases j <;> norm_num
  turnRatio_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  sum_turnRatio_le_one i := by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num

/-- Optimal cumulative outflow profile `(2, 4)` for `tramwayTwoByTwoLP`. -/
def tramwayTwoByTwoOpt : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 4

@[simp, grind =]
theorem tramwayTwoByTwoOpt_zero : tramwayTwoByTwoOpt 0 = 2 := rfl

@[simp, grind =]
theorem tramwayTwoByTwoOpt_one : tramwayTwoByTwoOpt 1 = 4 := rfl

/-- Unique optimal solution of the non-degenerate `Fin 2 → Fin 2` intersection linear program
`tramwayTwoByTwoLP`: `tramwayTwoByTwoOpt = (2, 4)` is feasible, saturates both downstream
receiving bounds `(4, 2)` while strictly throttling incoming approach `0` below its sending bound,
conserves total cumulative flow `6`, and is the unique feasible maximizer of `tramwayTotalFlow`. -/
theorem tramwayLP_two_by_two_unique_max :
    tramwayTwoByTwoOpt ∈ tramwayLPFeasible tramwayTwoByTwoLP ∧
      tramwayTotalFlow tramwayTwoByTwoOpt = 6 ∧
      ∑ j, tramwayInflow tramwayTwoByTwoLP tramwayTwoByTwoOpt j = 6 ∧
      tramwayInflow tramwayTwoByTwoLP tramwayTwoByTwoOpt 0 = 4 ∧
      tramwayInflow tramwayTwoByTwoLP tramwayTwoByTwoOpt 1 = 2 ∧
      IsMaxOn tramwayTotalFlow (tramwayLPFeasible tramwayTwoByTwoLP) tramwayTwoByTwoOpt ∧
      ∀ x ∈ tramwayLPFeasible tramwayTwoByTwoLP,
        IsMaxOn tramwayTotalFlow (tramwayLPFeasible tramwayTwoByTwoLP) x →
          x = tramwayTwoByTwoOpt := by
  have hmem : tramwayTwoByTwoOpt ∈ tramwayLPFeasible tramwayTwoByTwoLP := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [tramwayTwoByTwoOpt],
      fun i ↦ by fin_cases i <;> norm_num [tramwayTwoByTwoOpt, tramwayTwoByTwoLP],
      fun j ↦ by
        fin_cases j <;>
          norm_num [tramwayInflow, Fin.sum_univ_two, tramwayTwoByTwoOpt, tramwayTwoByTwoLP]⟩
  have htot : tramwayTotalFlow tramwayTwoByTwoOpt = 6 := by
    norm_num [tramwayTotalFlow, Fin.sum_univ_two, tramwayTwoByTwoOpt]
  have hin0 : tramwayInflow tramwayTwoByTwoLP tramwayTwoByTwoOpt 0 = 4 := by
    norm_num [tramwayInflow, Fin.sum_univ_two, tramwayTwoByTwoOpt, tramwayTwoByTwoLP]
  have hin1 : tramwayInflow tramwayTwoByTwoLP tramwayTwoByTwoOpt 1 = 2 := by
    norm_num [tramwayInflow, Fin.sum_univ_two, tramwayTwoByTwoOpt, tramwayTwoByTwoLP]
  have hsum_in : ∑ j, tramwayInflow tramwayTwoByTwoLP tramwayTwoByTwoOpt j = 6 := by
    rw [Fin.sum_univ_two, hin0, hin1]; norm_num
  have hub : ∀ y ∈ tramwayLPFeasible tramwayTwoByTwoLP, y 0 + y 1 ≤ 6 := fun y hy ↦ by
    have hy1 : y 1 ≤ 4 := hy.2.1 1
    have hrecv1 : (1 / 2 : ℝ) * y 0 + (1 / 4 : ℝ) * y 1 ≤ 2 := by
      simpa [tramwayInflow, Fin.sum_univ_two, tramwayTwoByTwoLP] using hy.2.2 1
    linarith
  refine ⟨hmem, htot, hsum_in, hin0, hin1, fun y hy ↦ ?_, fun x hx hxmax ↦ ?_⟩
  · change tramwayTotalFlow y ≤ tramwayTotalFlow tramwayTwoByTwoOpt
    rw [htot, tramwayTotalFlow_def, Fin.sum_univ_two]; exact hub y hy
  · have hx1 : x 1 ≤ 4 := hx.2.1 1
    have hrecv1 : (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 ≤ 2 := by
      simpa [tramwayInflow, Fin.sum_univ_two, tramwayTwoByTwoLP] using hx.2.2 1
    have hge6 : 6 ≤ x 0 + x 1 := by
      have hm : tramwayTotalFlow tramwayTwoByTwoOpt ≤ tramwayTotalFlow x := hxmax hmem
      rwa [htot, tramwayTotalFlow_def, Fin.sum_univ_two] at hm
    ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [tramwayTwoByTwoOpt_zero]; linarith
    · rw [Fin.eq_zero k, Fin.succ_zero_eq_one, tramwayTwoByTwoOpt_one]; linarith

end TwoByTwoExample

end Papers.arxiv_2607_07152
