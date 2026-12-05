module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, Francesca Giancola, Ivana
   Ljubić, Sara Mattia, "Modeling Network Congestion under Demand Uncertainty Using Wardrop
   Principles", arXiv:2608.18708, https://arxiv.org/abs/2608.18708. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2608_18708.Basic
public import Papers.arxiv_2608_18708.UncertaintySets
public import Papers.arxiv_2608_18708.Wardrop

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity


/-!
# Congestion Measures and BPR Travel Cost Functions

This module formalizes the latency and travel-cost modeling choices of Sections 5.1–5.2 of
`arXiv:2608.18708` (with Section 5.3 demand uncertainty sets split into
`Papers.arxiv_2608_18708.UncertaintySets`):
1. The three latency functions (`maxRatioLatency`, `sumRatioLatency`, `bprLatency`), proofs of
   `HasContinuousLatency`, the Big-$M$ epigraph MILP reformulation of maximum utilization, and the
   quadratic substitution `ϕ_a = f_a^2` for degree-4 BPR terms.
2. Integer-exponent BPR travel cost functions (`bprNatFun`), proofs of `HasRegularCosts`, and the
   polynomial degree invariance remark (`bprPoly`, showing `c(f) + f * c'(f)` has the same degree
   as `c(f)`).
3. Joint non-vacuity witness (`modelingDetails_joint_witness`) combining these latency and travel
   cost choices with the budgeted, ellipsoidal, and hose uncertainty sets from
   `UncertaintySets`.

## Main declarations

- `Papers.arxiv_2608_18708.maxRatioLatency`, `Papers.arxiv_2608_18708.sumRatioLatency`,
  `Papers.arxiv_2608_18708.bprFun`, `Papers.arxiv_2608_18708.bprNatFun`,
  `Papers.arxiv_2608_18708.bprLatency`.
- `Papers.arxiv_2608_18708.IsMaxRatioEpiFeasible`,
  `Papers.arxiv_2608_18708.IsMaxRatioEpiOptimal`,
  `Papers.arxiv_2608_18708.maxRatio_bigM_valid_of_flow_bounds`,
  `Papers.arxiv_2608_18708.maxRatioEpiOptimal_iff_isUpperOptimal`.
- `Papers.arxiv_2608_18708.bprNatFun_four_eq_quad`,
  `Papers.arxiv_2608_18708.bprLatency_four_eq_quad`,
  `Papers.arxiv_2608_18708.hasRegularCosts_bprNatFun`,
  `Papers.arxiv_2608_18708.bprPoly`,
  `Papers.arxiv_2608_18708.bprPoly_natDegree`,
  `Papers.arxiv_2608_18708.deriv_bprPoly_natDegree`,
  `Papers.arxiv_2608_18708.X_mul_deriv_bprPoly_natDegree`,
  `Papers.arxiv_2608_18708.bprPoly_add_X_mul_deriv_natDegree`.
- `Papers.arxiv_2608_18708.modelingDetails_joint_witness`.

## Source correspondence

Corresponds to `arXiv:2608.18708` (`modeling-details.tex`):
- `\label{sec:latency-functions}`, `\label{eq:bpr-function}`.
- `\label{eq:congestion-w-max-ratio}`, `\label{sec:handling-degree-4}`.
- `\label{sec:travel-costs}`, `\label{rem:structural-properties}`.

## Formalization Notes

- For `eq:epi-ref` (`modeling-details.tex:105-119`), `M` bounding `f_a / u_a` suffices alongside
  the standing nonnegativity `0 ≤ f_a` and `0 < u_a` (`modeling-details.tex:19, 131`).
- See `Papers.arxiv_2608_18708.UncertaintySets` for the ellipsoidal nonnegativity discrepancy at
  `modeling-details.tex:348-350`.
-/

public section

namespace Papers.arxiv_2608_18708

open Finset

/-! ### Latency Functions and Epigraph MILP Reformulation -/

section LatencyFunctions

/-- Maximum arc utilization latency `L(f) = max_{a} (f_a / u_a)` (`eq:max-ratio-fun`). -/
noncomputable def maxRatioLatency {ι : Type*} [Fintype ι] [Nonempty ι] (u f : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a / u a)

/-- Definitional unfolding of `maxRatioLatency`. -/
lemma maxRatioLatency_def {ι : Type*} [Fintype ι] [Nonempty ι] (u f : ι → ℝ) :
    maxRatioLatency u f = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a / u a) := by
  rw [maxRatioLatency]

/-- Every arc ratio `f a / u a` is at most `maxRatioLatency u f`. -/
lemma le_maxRatioLatency {ι : Type*} [Fintype ι] [Nonempty ι] (u f : ι → ℝ) (a : ι) :
    f a / u a ≤ maxRatioLatency u f := by
  rw [maxRatioLatency_def]
  exact Finset.le_sup' (fun b ↦ f b / u b) (Finset.mem_univ a)

/-- Upper-bound characterization for `maxRatioLatency`. -/
lemma maxRatioLatency_le {ι : Type*} [Fintype ι] [Nonempty ι] {u f : ι → ℝ} {r : ℝ}
    (h : ∀ a, f a / u a ≤ r) : maxRatioLatency u f ≤ r := by
  rw [maxRatioLatency_def]
  exact Finset.sup'_le _ _ fun a _ ↦ h a

/-- Total arc utilization latency `L(f) = ∑ a, f_a / u_a` (`eq:sum-ratio-fun`). -/
noncomputable def sumRatioLatency {ι : Type*} [Fintype ι] (u f : ι → ℝ) : ℝ :=
  ∑ a : ι, f a / u a

/-- Definitional unfolding of `sumRatioLatency`. -/
lemma sumRatioLatency_def {ι : Type*} [Fintype ι] (u f : ι → ℝ) :
    sumRatioLatency u f = ∑ a : ι, f a / u a := by
  rw [sumRatioLatency]

/-- Bureau of Public Roads (BPR) function `c_fix * (1 + α * (z / u) ^ β)` (`eq:bpr-function`). -/
noncomputable def bprFun (cFix α β u z : ℝ) : ℝ :=
  cFix * (1 + α * (z / u) ^ β)

/-- Definitional unfolding of `bprFun`. -/
lemma bprFun_def (cFix α β u z : ℝ) :
    bprFun cFix α β u z = cFix * (1 + α * (z / u) ^ β) := by
  rw [bprFun]

/-- Integer-exponent BPR function `c_fix * (1 + α * (z / u) ^ n)`. -/
noncomputable def bprNatFun (cFix α u : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  cFix * (1 + α * (z / u) ^ n)

/-- Definitional unfolding of `bprNatFun`. -/
lemma bprNatFun_def (cFix α u : ℝ) (n : ℕ) (z : ℝ) :
    bprNatFun cFix α u n z = cFix * (1 + α * (z / u) ^ n) := by
  rw [bprNatFun]

/-- `bprNatFun` coincides with `bprFun` at natural-number exponents. -/
theorem bprNatFun_eq_bprFun (cFix α u : ℝ) (n : ℕ) (z : ℝ) :
    bprNatFun cFix α u n z = bprFun cFix α (n : ℝ) u z := by
  rw [bprNatFun_def, bprFun_def, Real.rpow_natCast]

/-- BPR network latency `L(f) = ∑ a, bprFun (cFix a) α β (u a) (f a)`
(`eq:bpr-function-latency`). -/
noncomputable def bprLatency {ι : Type*} [Fintype ι] (cFix : ι → ℝ) (α β : ℝ)
    (u f : ι → ℝ) : ℝ :=
  ∑ a : ι, bprFun (cFix a) α β (u a) (f a)

/-- Definitional unfolding of `bprLatency`. -/
lemma bprLatency_def {ι : Type*} [Fintype ι] (cFix : ι → ℝ) (α β : ℝ) (u f : ι → ℝ) :
    bprLatency cFix α β u f = ∑ a : ι, bprFun (cFix a) α β (u a) (f a) := by
  rw [bprLatency]

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (hs : s.Nonempty) (g : α → X → ℝ) (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ g a x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hg a (Finset.mem_singleton_self a)
    · have hrest := ih hne fun b hb ↦ hg b (Finset.mem_cons_of_mem hb)
      have hfa := hg a (by simp)
      simpa only [Finset.sup'_cons hne] using hfa.max hrest

/-- `maxRatioLatency u` is continuous on the entire space `ι → ℝ`. -/
theorem continuous_maxRatioLatency {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    Continuous (maxRatioLatency u) := by
  have hfun : maxRatioLatency u =
      fun f ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a / u a) :=
    funext fun f ↦ maxRatioLatency_def u f
  rw [hfun]
  exact continuous_finset_sup' Finset.univ Finset.univ_nonempty (fun a (f : ι → ℝ) ↦ f a / u a)
    fun a _ ↦ by fun_prop

/-- The maximum utilization latency satisfies `HasContinuousLatency` (`as:latency-fun`) whenever
arc capacities `u a` are strictly positive. -/
theorem hasContinuousLatency_maxRatioLatency {V : Type*} [Fintype V]
    (N : TrafficNetwork V) [DecidableRel N.graph.Adj] [Nonempty (Arc N.graph)]
    {u : Arc N.graph → ℝ} (hu : ∀ a, 0 < u a) (hL : N.latency = maxRatioLatency u) :
    HasContinuousLatency N := by
  rw [hasContinuousLatency_iff, hL]
  refine ⟨(continuous_maxRatioLatency u).continuousOn, fun f hf ↦ ?_⟩
  obtain ⟨a₀⟩ := ‹Nonempty (Arc N.graph)›
  exact le_trans (div_nonneg (hf a₀) (hu a₀).le) (le_maxRatioLatency u f a₀)

/-- `sumRatioLatency u` is continuous on the entire space `ι → ℝ`. -/
theorem continuous_sumRatioLatency {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Continuous (sumRatioLatency u) := by
  have hfun : sumRatioLatency u = fun f ↦ ∑ a : ι, f a / u a :=
    funext fun f ↦ sumRatioLatency_def u f
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun a _ ↦ by fun_prop

/-- The total utilization latency satisfies `HasContinuousLatency` (`as:latency-fun`) whenever
arc capacities `u a` are strictly positive. -/
theorem hasContinuousLatency_sumRatioLatency {V : Type*} [Fintype V]
    (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    {u : Arc N.graph → ℝ} (hu : ∀ a, 0 < u a) (hL : N.latency = sumRatioLatency u) :
    HasContinuousLatency N := by
  rw [hasContinuousLatency_iff, hL]
  refine ⟨(continuous_sumRatioLatency u).continuousOn, fun f hf ↦ ?_⟩
  rw [sumRatioLatency_def]
  exact Finset.sum_nonneg fun a _ ↦ div_nonneg (hf a) (hu a).le

/-- The BPR latency satisfies `HasContinuousLatency` (`as:latency-fun`) whenever `0 < cFix a`,
`0 ≤ α`, `0 < β`, and `0 < u a`. -/
theorem hasContinuousLatency_bprLatency {V : Type*} [Fintype V]
    (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    {cFix u : Arc N.graph → ℝ} {α β : ℝ} (hc : ∀ a, 0 < cFix a) (hα : 0 ≤ α) (hβ : 0 < β)
    (hu : ∀ a, 0 < u a) (hL : N.latency = bprLatency cFix α β u) :
    HasContinuousLatency N := by
  rw [hasContinuousLatency_iff, hL]
  refine ⟨?_, fun f hf ↦ ?_⟩
  · have hfun : bprLatency cFix α β u =
        fun f ↦ ∑ a : Arc N.graph, cFix a * (1 + α * (f a / u a) ^ β) := by
      ext f; simp only [bprLatency_def, bprFun_def]
    rw [hfun]
    refine continuousOn_finsetSum Finset.univ fun a _ ↦ ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    have hdiv : Continuous (fun f : Arc N.graph → ℝ ↦ f a / u a) := by fun_prop
    exact hdiv.continuousOn.rpow_const fun _ _ ↦ Or.inr hβ.le
  · rw [bprLatency_def]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [bprFun_def]
    have hpow : 0 ≤ (f a / u a) ^ β := Real.rpow_nonneg (div_nonneg (hf a) (hu a).le) β
    exact mul_nonneg (hc a).le (by linarith [mul_nonneg hα hpow])

/-- Degree-4 BPR substitution `ϕ_a = f_a * f_a` (`sec:handling-degree-4`). -/
theorem bprNatFun_four_eq_quad {ι : Type*} (cFix α : ℝ) (u : ℝ) (f ϕ : ι → ℝ) (a : ι)
    (hϕ : ϕ a = f a * f a) :
    bprNatFun cFix α u 4 (f a) = cFix * (1 + (α / u ^ 4) * (ϕ a) ^ 2) := by
  rw [bprNatFun_def, hϕ, div_pow]
  ring

/-- Network-wide degree-4 BPR substitution `ϕ_a = f_a * f_a` (`sec:handling-degree-4`). -/
theorem bprLatency_four_eq_quad {ι : Type*} [Fintype ι] (cFix : ι → ℝ) (α : ℝ)
    (u f ϕ : ι → ℝ) (hϕ : ∀ a, ϕ a = f a * f a) :
    bprLatency cFix α 4 u f = ∑ a : ι, cFix a * (1 + (α / u a ^ 4) * (ϕ a) ^ 2) := by
  rw [bprLatency_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h4 : bprFun (cFix a) α 4 (u a) (f a) = bprNatFun (cFix a) α (u a) 4 (f a) := by
    rw [bprNatFun_eq_bprFun, Nat.cast_ofNat]
  rw [h4]
  exact bprNatFun_four_eq_quad (cFix a) α (u a) f ϕ a (hϕ a)

section EpigraphMilp
variable {V : Type*} [Fintype V]

/-- Feasible tuple `(d, f, w, lam)` for the epigraph MILP reformulation (`eq:epi-ref`) of the
maximum utilization congestion problem (`eq:congestion-w-max-ratio`). -/
def IsMaxRatioEpiFeasible (N : TrafficNetwork V)
    (F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)) (u : Arc N.graph → ℝ) (M : ℝ)
    (d : ↥N.commodities → ℝ) (f w : Arc N.graph → ℝ) (lam : ℝ) : Prop :=
  d ∈ N.uncertainty ∧ f ∈ F d ∧ (∀ a, Optimization.IsBinary (w a)) ∧
    ((by classical exact ∑ a : Arc N.graph, w a : ℝ) = 1) ∧ (∀ a, lam ≤ f a / u a + M * (1 - w a))

/-- Equivalence characterization of `IsMaxRatioEpiFeasible`. -/
@[simp, grind =] lemma isMaxRatioEpiFeasible_iff (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    (F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)) (u : Arc N.graph → ℝ) (M : ℝ)
    (d : ↥N.commodities → ℝ) (f w : Arc N.graph → ℝ) (lam : ℝ) :
    IsMaxRatioEpiFeasible N F u M d f w lam ↔
      d ∈ N.uncertainty ∧ f ∈ F d ∧ (∀ a, Optimization.IsBinary (w a)) ∧
        (∑ a : Arc N.graph, w a = 1) ∧ (∀ a, lam ≤ f a / u a + M * (1 - w a)) := by
  rw [IsMaxRatioEpiFeasible]; convert Iff.rfl

/-- Demand realization in a feasible epigraph tuple belongs to `N.uncertainty`. -/
theorem IsMaxRatioEpiFeasible.mem_uncertainty {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)} {u : Arc N.graph → ℝ} {M : ℝ}
    {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiFeasible N F u M d f w lam) : d ∈ N.uncertainty :=
  h.1

/-- Flow vector in a feasible epigraph tuple belongs to `F d`. -/
theorem IsMaxRatioEpiFeasible.mem_flows {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)} {u : Arc N.graph → ℝ} {M : ℝ}
    {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiFeasible N F u M d f w lam) : f ∈ F d :=
  h.2.1

/-- Binary integrality of `w` in a feasible epigraph tuple. -/
theorem IsMaxRatioEpiFeasible.binary {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)} {u : Arc N.graph → ℝ} {M : ℝ}
    {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiFeasible N F u M d f w lam) (a : Arc N.graph) :
    Optimization.IsBinary (w a) :=
  h.2.2.1 a

/-- Normalization `∑ a, w a = 1` in a feasible epigraph tuple. -/
theorem IsMaxRatioEpiFeasible.sum_eq_one {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)} {u : Arc N.graph → ℝ} {M : ℝ}
    {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiFeasible N F u M d f w lam) [DecidableRel N.graph.Adj] :
    ∑ a : Arc N.graph, w a = 1 :=
  (isMaxRatioEpiFeasible_iff N F u M d f w lam).mp h |>.2.2.2.1

/-- Epigraph Big-$M$ inequality in a feasible epigraph tuple. -/
theorem IsMaxRatioEpiFeasible.epi_le {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)} {u : Arc N.graph → ℝ} {M : ℝ}
    {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiFeasible N F u M d f w lam) (a : Arc N.graph) :
    lam ≤ f a / u a + M * (1 - w a) :=
  h.2.2.2.2 a

/-- Optimal tuple `(d, f, w, lam)` for the epigraph MILP reformulation (`eq:epi-ref`). -/
def IsMaxRatioEpiOptimal (N : TrafficNetwork V)
    (F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)) (u : Arc N.graph → ℝ) (M : ℝ)
    (d : ↥N.commodities → ℝ) (f w : Arc N.graph → ℝ) (lam : ℝ) : Prop :=
  IsMaxRatioEpiFeasible N F u M d f w lam ∧
    ∀ d' f' w' lam', IsMaxRatioEpiFeasible N F u M d' f' w' lam' → lam' ≤ lam

/-- Equivalence characterization of `IsMaxRatioEpiOptimal`. -/
@[simp, grind =] lemma isMaxRatioEpiOptimal_iff (N : TrafficNetwork V)
    (F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)) (u : Arc N.graph → ℝ) (M : ℝ)
    (d : ↥N.commodities → ℝ) (f w : Arc N.graph → ℝ) (lam : ℝ) :
    IsMaxRatioEpiOptimal N F u M d f w lam ↔
      IsMaxRatioEpiFeasible N F u M d f w lam ∧
        ∀ d' f' w' lam', IsMaxRatioEpiFeasible N F u M d' f' w' lam' → lam' ≤ lam := by
  rw [IsMaxRatioEpiOptimal]

/-- Feasibility projection from `IsMaxRatioEpiOptimal`. -/
theorem IsMaxRatioEpiOptimal.feasible {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)} {u : Arc N.graph → ℝ} {M : ℝ}
    {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiOptimal N F u M d f w lam) : IsMaxRatioEpiFeasible N F u M d f w lam :=
  (isMaxRatioEpiOptimal_iff N F u M d f w lam).mp h |>.1

/-- Optimality projection from `IsMaxRatioEpiOptimal`. -/
theorem IsMaxRatioEpiOptimal.le_lam {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)} {u : Arc N.graph → ℝ} {M : ℝ}
    {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiOptimal N F u M d f w lam)
    {d' : ↥N.commodities → ℝ} {f' w' : Arc N.graph → ℝ} {lam' : ℝ}
    (h' : IsMaxRatioEpiFeasible N F u M d' f' w' lam') : lam' ≤ lam :=
  (isMaxRatioEpiOptimal_iff N F u M d f w lam).mp h |>.2 d' f' w' lam' h'

private lemma epiFeasible_le_maxRatioLatency {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    [Nonempty (Arc N.graph)] {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {u : Arc N.graph → ℝ} {M : ℝ} {d : ↥N.commodities → ℝ} {f w : Arc N.graph → ℝ} {lam : ℝ}
    (h : IsMaxRatioEpiFeasible N F u M d f w lam) :
    lam ≤ maxRatioLatency u f := by
  obtain ⟨_, _, hbin, hsum, hepi⟩ := (isMaxRatioEpiFeasible_iff N F u M d f w lam).mp h
  have hex : ∃ a₀ : Arc N.graph, w a₀ = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a, w a = 0 := fun a ↦ (hbin a).eq_zero_of_ne_one (hnone a)
    have hs : ∑ a : Arc N.graph, w a = 0 := Finset.sum_eq_zero fun a _ ↦ hzero a
    linarith
  rcases hex with ⟨a₀, ha₀⟩
  have hle := hepi a₀
  rw [ha₀, sub_self, mul_zero, add_zero] at hle
  exact hle.trans (le_maxRatioLatency u f a₀)

private lemma exists_epiFeasible_of_mem {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    [Nonempty (Arc N.graph)] {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {u : Arc N.graph → ℝ} {M : ℝ}
    (hdiff : ∀ d ∈ N.uncertainty, ∀ f ∈ F d, ∀ a b, f b / u b - f a / u a ≤ M)
    {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty)
    {f : Arc N.graph → ℝ} (hf : f ∈ F d) :
    ∃ w : Arc N.graph → ℝ, IsMaxRatioEpiFeasible N F u M d f w (maxRatioLatency u f) := by
  classical
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ f a / u a)
  refine ⟨fun a ↦ if a = a₀ then 1 else 0,
    (isMaxRatioEpiFeasible_iff N F u M d f _ (maxRatioLatency u f)).mpr
      ⟨hd, hf, fun a ↦ Optimization.isBinary_ite _, ?_, ?_⟩⟩
  · simp
  · intro a
    rw [maxRatioLatency_def, ha₀]
    split_ifs with ha
    · subst ha; ring_nf; exact le_rfl
    · have hM := hdiff d hd f hf a a₀
      linarith

/-- Sufficiency of `M = max_{a} (fBar a / u a)` (`modeling-details.tex:131`) whenever
`0 ≤ f a ≤ fBar a` and `0 < u a`. -/
theorem maxRatio_bigM_valid_of_flow_bounds (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    [Nonempty (Arc N.graph)] {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {u fBar : Arc N.graph → ℝ} (hu : ∀ a, 0 < u a)
    (hbound : ∀ d ∈ N.uncertainty, ∀ f ∈ F d, ∀ a, f a ≤ fBar a) :
    ∀ d ∈ N.uncertainty, ∀ f ∈ F d, ∀ a, f a / u a ≤ maxRatioLatency u fBar := by
  intro d hd f hf a
  have h1 : f a / u a ≤ fBar a / u a := div_le_div_of_nonneg_right (hbound d hd f hf a) (hu a).le
  exact h1.trans (le_maxRatioLatency u fBar a)

/-- Exact equivalence between the upper-level maximum utilization problem
(`eq:congestion-w-max-ratio`) and its epigraph MILP reformulation (`eq:epi-ref`) under standing
nonnegativity `0 ≤ f a`, `0 < u a`, and valid Big-$M$ upper bound `f a / u a ≤ M`. -/
theorem maxRatioEpiOptimal_iff_isUpperOptimal (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    [Nonempty (Arc N.graph)] {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {u : Arc N.graph → ℝ} {M : ℝ} (hu : ∀ a, 0 < u a)
    (hnonneg : ∀ d ∈ N.uncertainty, ∀ f ∈ F d, ∀ a, 0 ≤ f a)
    (hM : ∀ d ∈ N.uncertainty, ∀ f ∈ F d, ∀ a, f a / u a ≤ M)
    (hL : N.latency = maxRatioLatency u)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ) :
    IsUpperOptimal N F d f ↔
      ∃ w lam, IsMaxRatioEpiOptimal N F u M d f w lam ∧ lam = maxRatioLatency u f := by
  have hdiff : ∀ d ∈ N.uncertainty, ∀ f ∈ F d, ∀ a b, f b / u b - f a / u a ≤ M := by
    intro d' hd' f' hf' a b
    have ha : 0 ≤ f' a / u a := div_nonneg (hnonneg d' hd' f' hf' a) (hu a).le
    have hb : f' b / u b ≤ M := hM d' hd' f' hf' b
    linarith
  constructor
  · intro hup
    obtain ⟨w, hw⟩ := exists_epiFeasible_of_mem hdiff hup.mem_uncertainty hup.mem_flows
    refine ⟨w, maxRatioLatency u f, ⟨hw, fun d' f' w' lam' h' ↦ ?_⟩, rfl⟩
    have h1 := epiFeasible_le_maxRatioLatency h'
    have h2 := hup.le_latency h'.1 h'.2.1
    rw [hL] at h2
    exact h1.trans h2
  · rintro ⟨w, lam, ⟨hfeas, hopt⟩, rfl⟩
    rw [isUpperOptimal_iff]
    refine ⟨hfeas.1, hfeas.2.1, fun d' hd' f' hf' ↦ ?_⟩
    obtain ⟨w', hw'⟩ := exists_epiFeasible_of_mem hdiff hd' hf'
    rw [hL]
    exact hopt d' f' w' (maxRatioLatency u f') hw'

end EpigraphMilp
end LatencyFunctions

/-! ### BPR Travel Cost Regularity and Polynomial Degree Invariance -/

section BprCostsAndPolynomial

/-- Each integer-exponent BPR cost function `bprNatFun cFix α u n` is strictly positive, convex,
monotone, and `C^1` on `Set.Ici 0` whenever `0 < cFix`, `0 ≤ α`, and `0 < u`. -/
theorem hasRegularCosts_bprNatFun {V : Type*} (N : TrafficNetwork V)
    {cFix u : Arc N.graph → ℝ} {α : ℝ} {n : ℕ}
    (hc : ∀ a, 0 < cFix a) (hα : 0 ≤ α) (hu : ∀ a, 0 < u a)
    (hcost : N.cost = fun a z ↦ bprNatFun (cFix a) α (u a) n z) :
    HasRegularCosts N := by
  rw [hasRegularCosts_iff, hcost]
  refine ⟨fun a z hz ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · dsimp only
    rw [bprNatFun_def]
    have hpow : 0 ≤ (z / u a) ^ n := pow_nonneg (div_nonneg hz (hu a).le) n
    exact mul_pos (hc a) (by linarith [mul_nonneg hα hpow])
  · have hfn : (fun z ↦ bprNatFun (cFix a) α (u a) n z) =
        (fun _ ↦ cFix a) + (cFix a * (α / u a ^ n)) • (fun z : ℝ ↦ z ^ n) := by
      ext z; simp only [bprNatFun_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_pow]; ring
    change ConvexOn ℝ (Set.Ici 0) (fun z ↦ bprNatFun (cFix a) α (u a) n z)
    rw [hfn]
    have hcoeff : 0 ≤ cFix a * (α / u a ^ n) :=
      mul_nonneg (hc a).le (div_nonneg hα (pow_nonneg (hu a).le n))
    exact (convexOn_const (cFix a) (convex_Ici 0)).add ((convexOn_pow n).smul hcoeff)
  · intro x hx y hy hxy
    dsimp only
    simp only [bprNatFun_def]
    have hdiv : 0 ≤ x / u a := div_nonneg hx (hu a).le
    have hle : x / u a ≤ y / u a := div_le_div_of_nonneg_right hxy (hu a).le
    have hc0 : 0 ≤ cFix a := (hc a).le
    have hpow : (x / u a) ^ n ≤ (y / u a) ^ n := pow_le_pow_left₀ hdiv hle n
    gcongr
  · have hfn : (fun z ↦ bprNatFun (cFix a) α (u a) n z) =
        fun z ↦ cFix a * (1 + α * ((u a)⁻¹ * z) ^ n) := by
      ext z; simp only [bprNatFun_def, div_eq_inv_mul]
    change ContDiffOn ℝ 1 (fun z ↦ bprNatFun (cFix a) α (u a) n z) (Set.Ici 0)
    rw [hfn]
    exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).pow n)))).contDiffOn

/-- Polynomial representation of the integer-exponent BPR cost function
(`rem:structural-properties`). -/
noncomputable def bprPoly (cFix α u : ℝ) (n : ℕ) : Polynomial ℝ :=
  Polynomial.C cFix * (1 + Polynomial.C (α / u ^ n) * Polynomial.X ^ n)

/-- Definitional unfolding of `bprPoly`. -/
lemma bprPoly_def (cFix α u : ℝ) (n : ℕ) :
    bprPoly cFix α u n = Polynomial.C cFix * (1 + Polynomial.C (α / u ^ n) * Polynomial.X ^ n) := by
  rw [bprPoly]

/-- Evaluation of `bprPoly` recovers `bprNatFun`. -/
@[simp] theorem bprPoly_eval (cFix α u : ℝ) (n : ℕ) (z : ℝ) :
    (bprPoly cFix α u n).eval z = bprNatFun cFix α u n z := by
  rw [bprPoly_def, bprNatFun_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  ring

/-- Explicit decomposition of `bprPoly cFix α u n` into constant and degree-`n` terms. -/
theorem bprPoly_eq_C_add (cFix α u : ℝ) (n : ℕ) :
    bprPoly cFix α u n =
      Polynomial.C cFix + Polynomial.C (cFix * (α / u ^ n)) * Polynomial.X ^ n := by
  rw [bprPoly_def, mul_add, mul_one, ← mul_assoc, ← map_mul]

/-- Algebraic derivative formula for `bprPoly`. -/
theorem derivative_bprPoly (cFix α u : ℝ) (n : ℕ) :
    Polynomial.derivative (bprPoly cFix α u n) =
      Polynomial.C (cFix * (α / u ^ n) * (n : ℝ)) * Polynomial.X ^ (n - 1) := by
  rw [bprPoly_eq_C_add, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_C_mul_X_pow]

/-- `X * derivative (bprPoly cFix α u n)` for `1 ≤ n`. -/
theorem X_mul_derivative_bprPoly (cFix α u : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.X * Polynomial.derivative (bprPoly cFix α u n) =
      Polynomial.C (cFix * (α / u ^ n) * (n : ℝ)) * Polynomial.X ^ n := by
  rw [derivative_bprPoly, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]

/-- Marginal SO polynomial `bprPoly + X * derivative bprPoly` for `1 ≤ n`. -/
theorem bprPoly_add_X_mul_derivative (cFix α u : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    bprPoly cFix α u n + Polynomial.X * Polynomial.derivative (bprPoly cFix α u n) =
      Polynomial.C cFix +
        Polynomial.C (cFix * (α / u ^ n) * (1 + (n : ℝ))) * Polynomial.X ^ n := by
  rw [X_mul_derivative_bprPoly cFix α u hn, bprPoly_eq_C_add, add_assoc, ← add_mul, ← map_add]
  congr 2; ring_nf

/-- For `z ≥ 0` and `1 ≤ n`, the SO marginal travel cost `c(z) + z * c'(z)` in `soReducedCost`
equals evaluation of `bprPoly + X * derivative bprPoly` at `z`. -/
theorem bprNatFun_soMarginalCost_eq_eval (cFix α u : ℝ) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    bprNatFun cFix α u n z + z * derivWithin (bprNatFun cFix α u n) (Set.Ici 0) z =
      (bprPoly cFix α u n + Polynomial.X * Polynomial.derivative (bprPoly cFix α u n)).eval z := by
  have hfun : bprNatFun cFix α u n = fun t ↦ (bprPoly cFix α u n).eval t := by
    ext t; exact (bprPoly_eval cFix α u n t).symm
  have hderiv : derivWithin (bprNatFun cFix α u n) (Set.Ici 0) z =
      (Polynomial.derivative (bprPoly cFix α u n)).eval z := by
    rw [hfun]
    exact ((bprPoly cFix α u n).hasDerivWithinAt z (Set.Ici 0)).derivWithin
      ((uniqueDiffOn_Ici (0 : ℝ)) z hz)
  rw [hderiv, ← bprPoly_eval cFix α u n z]
  simp

/-- `bprPoly` is nonzero whenever `1 ≤ n`, `cFix ≠ 0`, `α ≠ 0`, and `u ≠ 0`. -/
theorem bprPoly_ne_zero {cFix α u : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc : cFix ≠ 0) (hα : α ≠ 0) (hu : u ≠ 0) :
    bprPoly cFix α u n ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff n) hzero
  rw [bprPoly_eq_C_add, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    at hcoeff
  have hpos : 0 < n := hn
  simp [hpos.ne'] at hcoeff
  tauto

/-- `bprPoly` has degree `n` when `1 ≤ n`, `cFix ≠ 0`, `α ≠ 0`, and `u ≠ 0`
(`rem:structural-properties`). -/
theorem bprPoly_natDegree {cFix α u : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc : cFix ≠ 0) (hα : α ≠ 0) (hu : u ≠ 0) :
    (bprPoly cFix α u n).natDegree = n := by
  rw [bprPoly_eq_C_add]
  have hlead : cFix * (α / u ^ n) ≠ 0 :=
    mul_ne_zero hc (div_ne_zero hα (pow_ne_zero n hu))
  have hlt : (Polynomial.C cFix).natDegree <
      (Polynomial.C (cFix * (α / u ^ n)) * Polynomial.X ^ n).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow n _ hlead]
    exact hn
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
    Polynomial.natDegree_C_mul_X_pow n _ hlead]

/-- `derivative (bprPoly cFix α u n)` has degree `n - 1` when `1 ≤ n`, `cFix ≠ 0`, `α ≠ 0`, and
`u ≠ 0` (`rem:structural-properties`). -/
theorem deriv_bprPoly_natDegree {cFix α u : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc : cFix ≠ 0) (hα : α ≠ 0) (hu : u ≠ 0) :
    (Polynomial.derivative (bprPoly cFix α u n)).natDegree = n - 1 := by
  rw [derivative_bprPoly]
  have hlead : cFix * (α / u ^ n) * (n : ℝ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hc (div_ne_zero hα (pow_ne_zero n hu))) ?_
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  exact Polynomial.natDegree_C_mul_X_pow (n - 1) _ hlead

/-- `X * derivative (bprPoly cFix α u n)` has degree `n` when `1 ≤ n`, `cFix ≠ 0`, `α ≠ 0`, and
`u ≠ 0` (`rem:structural-properties`). -/
theorem X_mul_deriv_bprPoly_natDegree {cFix α u : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc : cFix ≠ 0) (hα : α ≠ 0) (hu : u ≠ 0) :
    (Polynomial.X * Polynomial.derivative (bprPoly cFix α u n)).natDegree = n := by
  rw [X_mul_derivative_bprPoly cFix α u hn]
  have hlead : cFix * (α / u ^ n) * (n : ℝ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hc (div_ne_zero hα (pow_ne_zero n hu))) ?_
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  exact Polynomial.natDegree_C_mul_X_pow n _ hlead

/-- The SO marginal cost polynomial `bprPoly + X * derivative bprPoly` has the exact same degree
`n` as `bprPoly` when `1 ≤ n`, `cFix ≠ 0`, `α ≠ 0`, and `u ≠ 0` (`rem:structural-properties`). -/
theorem bprPoly_add_X_mul_deriv_natDegree {cFix α u : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc : cFix ≠ 0) (hα : α ≠ 0) (hu : u ≠ 0) :
    (bprPoly cFix α u n + Polynomial.X * Polynomial.derivative (bprPoly cFix α u n)).natDegree =
      n := by
  rw [bprPoly_add_X_mul_derivative cFix α u hn]
  have hlead : cFix * (α / u ^ n) * (1 + (n : ℝ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hc (div_ne_zero hα (pow_ne_zero n hu))) ?_
    positivity
  have hlt : (Polynomial.C cFix).natDegree <
      (Polynomial.C (cFix * (α / u ^ n) * (1 + (n : ℝ))) * Polynomial.X ^ n).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow n _ hlead]
    exact hn
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
    Polynomial.natDegree_C_mul_X_pow n _ hlead]

end BprCostsAndPolynomial

section Witnesses

/-- Non-vacuity witness on a non-degenerate 3-node, 3-arc, 2-commodity network satisfying
`IsCommodityConnected`, `HasUncertaintyAssumptions` (for budgeted, ellipsoidal, and hose
uncertainty), `HasContinuousLatency` (for maximum utilization, total utilization, and BPR
latencies), and `HasRegularCosts` (for degree-4 BPR travel costs with `α = 0.15`). -/
theorem modelingDetails_joint_witness :
    let G : Digraph (Fin 3) := ⟨fun i j ↦ i < j⟩
    let S : Finset (Fin 3) := {0}
    let T : Finset (Fin 3) := {1, 2}
    let K : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2)}
    let dBar : ↥K → ℝ := fun _ ↦ 2
    let δ : ↥K → ℝ := fun _ ↦ 1
    let cFix : Arc G → ℝ := fun _ ↦ 1
    let u : Arc G → ℝ := fun _ ↦ 2
    let hne : Nonempty (Arc G) := ⟨⟨(0, 1), by decide⟩⟩
    let N : TrafficNetwork (Fin 3) :=
      { graph := G
        origins := S
        destinations := T
        commodities := K
        commodities_subset := by decide
        uncertainty := budgetedUncertainty dBar δ 1
        latency := @maxRatioLatency (Arc G) _ hne u
        cost := fun a z ↦ bprNatFun (cFix a) (3 / 20) (u a) 4 z }
    IsCommodityConnected N ∧
      HasUncertaintyAssumptions N ∧
      HasUncertaintyAssumptions { N with uncertainty := ellipsoidalUncertainty dBar δ 1 } ∧
      HasUncertaintyAssumptions
        { N with uncertainty := hoseUncertainty K (hoseBoundFromBudgeted K dBar δ 1) } ∧
      HasContinuousLatency N ∧
      HasContinuousLatency { N with latency := sumRatioLatency u } ∧
      HasContinuousLatency { N with latency := bprLatency cFix (3 / 20) 4 u } ∧
      HasRegularCosts N := by
  intro G S T K dBar δ cFix u hne N
  have hu : ∀ a : Arc G, 0 < u a := fun _ ↦ by norm_num
  have hc : ∀ a : Arc G, 0 < cFix a := fun _ ↦ by norm_num
  have hconn : IsCommodityConnected N := by
    rw [isCommodityConnected_iff]
    intro k hk
    simp only [N, K, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Relation.ReflTransGen.single (by decide)
  have hbud := hasUncertaintyAssumptions_budgetedUncertainty N (dBar := dBar) (δ := δ) (Γ := 1)
    (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) rfl
  have hellip := hasUncertaintyAssumptions_ellipsoidalUncertainty
    { N with uncertainty := ellipsoidalUncertainty dBar δ 1 }
    (dBar := dBar) (δ := δ) (ρ := 1) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) rfl
  have hhose := hasUncertaintyAssumptions_hoseUncertainty
    { N with uncertainty := hoseUncertainty K (hoseBoundFromBudgeted K dBar δ 1) }
    (hoseBoundFromBudgeted_nonneg K 1 (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)) rfl
  have hmax := @hasContinuousLatency_maxRatioLatency _ _ N _ hne u hu rfl
  have hsum := hasContinuousLatency_sumRatioLatency { N with latency := sumRatioLatency u } hu rfl
  have hbprL := hasContinuousLatency_bprLatency
    { N with latency := bprLatency cFix (3 / 20) 4 u } hc (by norm_num) (by norm_num) hu rfl
  have hbprC := hasRegularCosts_bprNatFun N hc (by norm_num) hu rfl
  exact ⟨hconn, hbud, hellip, hhose, hmax, hsum, hbprL, hbprC⟩

end Witnesses

end Papers.arxiv_2608_18708
