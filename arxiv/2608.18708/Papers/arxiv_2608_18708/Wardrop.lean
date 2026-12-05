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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_18708.Basic


/-!
# Wardrop Equilibrium Problems, Congestion Ratio, KKT, and Big-$M$ MINLP Formulations

This module defines the User Equilibrium (UE) and System Optimum (SO) lower-level optimization
problems, upper-level worst-case congestion optimality, congestion ratio, and the single-level
KKT/MPEC and Big-$M$ MINLP reformulations.

## Main declarations

- `Papers.arxiv_2608_18708.ueObjective`, `Papers.arxiv_2608_18708.soObjective`,
  `Papers.arxiv_2608_18708.IsUserEquilibrium`, `Papers.arxiv_2608_18708.IsSystemOptimum`,
  `Papers.arxiv_2608_18708.ueFlowSet`, `Papers.arxiv_2608_18708.soFlowSet`.
- `Papers.arxiv_2608_18708.IsUpperOptimal`, `Papers.arxiv_2608_18708.congestionRatio`.
- `Papers.arxiv_2608_18708.ueReducedCost`, `Papers.arxiv_2608_18708.soReducedCost`,
  `Papers.arxiv_2608_18708.IsUeKkt`, `Papers.arxiv_2608_18708.IsSoKkt`,
  `Papers.arxiv_2608_18708.IsUeMinlp`, `Papers.arxiv_2608_18708.IsSoMinlp`,
  `Papers.arxiv_2608_18708.IsUeMinlpOptimal`, `Papers.arxiv_2608_18708.IsSoMinlpOptimal`.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `problem-statement.tex`: `\label{eq:upper-level-problem}`, and Section
  `\label{sec:congestion-ratio}`.
- `formulations.tex`: `\label{eq:user-equi:kkt}`, and `\label{eq:minlp-ref:so}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18708

section WardropObjectives
variable {V : Type*} [Fintype V]

/-- Beckmann User Equilibrium (UE) objective `∑_{a ∈ A} ∫_0^{f_a} c_a(ξ) dξ` (`eq:user-equi`). -/
noncomputable def ueObjective (N : TrafficNetwork V) (f : Arc N.graph → ℝ) : ℝ := by
  classical exact ∑ a : Arc N.graph, ∫ ξ in (0 : ℝ)..f a, N.cost a ξ

/-- Definitional unfolding of `ueObjective` when `N.graph.Adj` is decidable. -/
lemma ueObjective_def (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    (f : Arc N.graph → ℝ) :
    ueObjective N f = ∑ a : Arc N.graph, ∫ ξ in (0 : ℝ)..f a, N.cost a ξ := by
  rw [ueObjective]; convert rfl

/-- System Optimum (SO) total travel-time objective `∑_{a ∈ A} c_a(f_a) f_a` (`eq:system-opt`). -/
noncomputable def soObjective (N : TrafficNetwork V) (f : Arc N.graph → ℝ) : ℝ := by
  classical exact ∑ a : Arc N.graph, N.cost a (f a) * f a

/-- Definitional unfolding of `soObjective` when `N.graph.Adj` is decidable. -/
lemma soObjective_def (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    (f : Arc N.graph → ℝ) :
    soObjective N f = ∑ a : Arc N.graph, N.cost a (f a) * f a := by
  rw [soObjective]; convert rfl

section EquilibriumDefs
variable [DecidableEq V]

/-- `(f, x)` is an optimal solution to the User Equilibrium problem (`eq:user-equi`) at demand
realization `d`. -/
def IsUserEquilibrium (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) : Prop :=
  IsFeasibleFlow N d f x ∧ ∀ f' x', IsFeasibleFlow N d f' x' → ueObjective N f ≤ ueObjective N f'

/-- Equivalence characterization of `IsUserEquilibrium`. -/
@[simp, grind =] lemma isUserEquilibrium_iff {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ} :
    IsUserEquilibrium N d f x ↔
      IsFeasibleFlow N d f x ∧
        ∀ f' x', IsFeasibleFlow N d f' x' → ueObjective N f ≤ ueObjective N f' := by
  rw [IsUserEquilibrium]

/-- Feasibility of a User Equilibrium solution `(f, x)`. -/
theorem IsUserEquilibrium.feasible {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsUserEquilibrium N d f x) : IsFeasibleFlow N d f x :=
  (isUserEquilibrium_iff.mp h).1

/-- Objective optimality of a User Equilibrium solution `(f, x)`. -/
theorem IsUserEquilibrium.le_objective {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsUserEquilibrium N d f x) {f' : Arc N.graph → ℝ} {x' : ↥N.origins → Arc N.graph → ℝ}
    (hf' : IsFeasibleFlow N d f' x') : ueObjective N f ≤ ueObjective N f' :=
  (isUserEquilibrium_iff.mp h).2 f' x' hf'

/-- `(f, x)` is an optimal solution to the System Optimum problem (`eq:system-opt`) at demand
realization `d`. -/
def IsSystemOptimum (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) : Prop :=
  IsFeasibleFlow N d f x ∧ ∀ f' x', IsFeasibleFlow N d f' x' → soObjective N f ≤ soObjective N f'

/-- Equivalence characterization of `IsSystemOptimum`. -/
@[simp, grind =] lemma isSystemOptimum_iff {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ} :
    IsSystemOptimum N d f x ↔
      IsFeasibleFlow N d f x ∧
        ∀ f' x', IsFeasibleFlow N d f' x' → soObjective N f ≤ soObjective N f' := by
  rw [IsSystemOptimum]

/-- Feasibility of a System Optimum solution `(f, x)`. -/
theorem IsSystemOptimum.feasible {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsSystemOptimum N d f x) : IsFeasibleFlow N d f x :=
  (isSystemOptimum_iff.mp h).1

/-- Objective optimality of a System Optimum solution `(f, x)`. -/
theorem IsSystemOptimum.le_objective {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsSystemOptimum N d f x) {f' : Arc N.graph → ℝ} {x' : ↥N.origins → Arc N.graph → ℝ}
    (hf' : IsFeasibleFlow N d f' x') : soObjective N f ≤ soObjective N f' :=
  (isSystemOptimum_iff.mp h).2 f' x' hf'

/-- Set of optimal UE arc flows `F^{UE}(d)` for demand `d`. -/
def ueFlowSet (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) : Set (Arc N.graph → ℝ) :=
  {f | ∃ x, IsUserEquilibrium N d f x}

/-- Set of optimal SO arc flows `F^{SO}(d)` for demand `d`. -/
def soFlowSet (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) : Set (Arc N.graph → ℝ) :=
  {f | ∃ x, IsSystemOptimum N d f x}

/-- Membership characterization for `ueFlowSet`. -/
@[simp, grind =] lemma mem_ueFlowSet_iff {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} :
    f ∈ ueFlowSet N d ↔ ∃ x, IsUserEquilibrium N d f x := by
  rw [ueFlowSet, Set.mem_ofPred_eq]

/-- Membership characterization for `soFlowSet`. -/
@[simp, grind =] lemma mem_soFlowSet_iff {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} :
    f ∈ soFlowSet N d ↔ ∃ x, IsSystemOptimum N d f x := by
  rw [soFlowSet, Set.mem_ofPred_eq]

end EquilibriumDefs
end WardropObjectives

section UpperLevelAndRatio
variable {V : Type*}

/-- Upper-level optimality in the congestion model `max_{d ∈ 𝒰, f ∈ F(d)} L(f)`
(`eq:upper-level-problem`) parameterized by a lower-level response map `F`. -/
def IsUpperOptimal (N : TrafficNetwork V)
    (F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ))
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ) : Prop :=
  d ∈ N.uncertainty ∧ f ∈ F d ∧ ∀ d' ∈ N.uncertainty, ∀ f' ∈ F d', N.latency f' ≤ N.latency f

/-- Equivalence characterization of `IsUpperOptimal`. -/
@[simp, grind =] lemma isUpperOptimal_iff {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} :
    IsUpperOptimal N F d f ↔
      d ∈ N.uncertainty ∧ f ∈ F d ∧
        ∀ d' ∈ N.uncertainty, ∀ f' ∈ F d', N.latency f' ≤ N.latency f := by
  rw [IsUpperOptimal]

/-- Upper-level optimal demand lies in `N.uncertainty`. -/
theorem IsUpperOptimal.mem_uncertainty {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    (h : IsUpperOptimal N F d f) : d ∈ N.uncertainty :=
  (isUpperOptimal_iff.mp h).1

/-- Upper-level optimal arc flow lies in `F d`. -/
theorem IsUpperOptimal.mem_flows {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    (h : IsUpperOptimal N F d f) : f ∈ F d :=
  (isUpperOptimal_iff.mp h).2.1

/-- Upper-level optimal pair `(d, f)` attains the maximum latency over all `d' ∈ 𝒰`, `f' ∈ F d'`.
-/
theorem IsUpperOptimal.le_latency {N : TrafficNetwork V}
    {F : (↥N.commodities → ℝ) → Set (Arc N.graph → ℝ)}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    (h : IsUpperOptimal N F d f) {d' : ↥N.commodities → ℝ} (hd' : d' ∈ N.uncertainty)
    {f' : Arc N.graph → ℝ} (hf' : f' ∈ F d') : N.latency f' ≤ N.latency f :=
  (isUpperOptimal_iff.mp h).2.2 d' hd' f' hf'

/-- Congestion ratio `CR = L(f^{UE}) / L(f^{SO})` comparing worst-case UE and SO latencies
(Section `\label{sec:congestion-ratio}`). -/
noncomputable def congestionRatio (N : TrafficNetwork V)
    (fUE fSO : Arc N.graph → ℝ) : ℝ :=
  N.latency fUE / N.latency fSO

/-- Definitional unfolding of `congestionRatio`. -/
lemma congestionRatio_def (N : TrafficNetwork V) (fUE fSO : Arc N.graph → ℝ) :
    congestionRatio N fUE fSO = N.latency fUE / N.latency fSO := by
  rw [congestionRatio]

/-- For strictly positive `L(fSO)`, `CR < 1` if and only if `L(fUE) < L(fSO)`. -/
theorem congestionRatio_lt_one_iff {N : TrafficNetwork V} {fUE fSO : Arc N.graph → ℝ}
    (hpos : 0 < N.latency fSO) :
    congestionRatio N fUE fSO < 1 ↔ N.latency fUE < N.latency fSO := by
  rw [congestionRatio_def, div_lt_one hpos]

end UpperLevelAndRatio

section KktAndMinlp
variable {V : Type*}

/-- UE KKT reduced cost `c_a(f_a) + τ^s_i - τ^s_j` on arc `a = (i, j)` for origin `s`
(`eq:user-equi:kkt-complementarity`). -/
def ueReducedCost (N : TrafficNetwork V) (f : Arc N.graph → ℝ)
    (τ : ↥N.origins → V → ℝ) (s : ↥N.origins) (a : Arc N.graph) : ℝ :=
  N.cost a (f a) + τ s a.1.1 - τ s a.1.2

/-- SO KKT reduced cost `c_a(f_a) + f_a c'_a(f_a) + τ^s_i - τ^s_j` on arc `a = (i, j)` for
origin `s` (`eq:system-opt:kkt-complementarity`). Here `c'_a` is `derivWithin (N.cost a) (Ici 0)`.
-/
noncomputable def soReducedCost (N : TrafficNetwork V) (f : Arc N.graph → ℝ)
    (τ : ↥N.origins → V → ℝ) (s : ↥N.origins) (a : Arc N.graph) : ℝ :=
  N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a) + τ s a.1.1 - τ s a.1.2

/-- Definitional unfolding of `ueReducedCost`. -/
lemma ueReducedCost_def (N : TrafficNetwork V) (f : Arc N.graph → ℝ)
    (τ : ↥N.origins → V → ℝ) (s : ↥N.origins) (a : Arc N.graph) :
    ueReducedCost N f τ s a = N.cost a (f a) + τ s a.1.1 - τ s a.1.2 := by
  rw [ueReducedCost]

/-- Definitional unfolding of `soReducedCost`. -/
lemma soReducedCost_def (N : TrafficNetwork V) (f : Arc N.graph → ℝ)
    (τ : ↥N.origins → V → ℝ) (s : ↥N.origins) (a : Arc N.graph) :
    soReducedCost N f τ s a =
      N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a) +
        τ s a.1.1 - τ s a.1.2 := by
  rw [soReducedCost]

variable [Fintype V] [DecidableEq V]

/-- UE KKT system `eq:user-equi:kkt` for demand `d` and multiplier `τ`. -/
def IsUeKkt (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → V → ℝ) : Prop :=
  IsFeasibleFlow N d f x ∧
    ∀ s : ↥N.origins, ∀ a : Arc N.graph,
      0 ≤ ueReducedCost N f τ s a ∧ ueReducedCost N f τ s a * x s a = 0

/-- SO KKT system `eq:system-opt:kkt` for demand `d` and multiplier `τ`. -/
def IsSoKkt (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → V → ℝ) : Prop :=
  IsFeasibleFlow N d f x ∧
    ∀ s : ↥N.origins, ∀ a : Arc N.graph,
      0 ≤ soReducedCost N f τ s a ∧ soReducedCost N f τ s a * x s a = 0

/-- Equivalence characterization of `IsUeKkt`. -/
@[simp, grind =] lemma isUeKkt_iff {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ} :
    IsUeKkt N d f x τ ↔
      IsFeasibleFlow N d f x ∧
        ∀ s : ↥N.origins, ∀ a : Arc N.graph,
          0 ≤ ueReducedCost N f τ s a ∧ ueReducedCost N f τ s a * x s a = 0 := by
  rw [IsUeKkt]

/-- Equivalence characterization of `IsSoKkt`. -/
@[simp, grind =] lemma isSoKkt_iff {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ} :
    IsSoKkt N d f x τ ↔
      IsFeasibleFlow N d f x ∧
        ∀ s : ↥N.origins, ∀ a : Arc N.graph,
          0 ≤ soReducedCost N f τ s a ∧ soReducedCost N f τ s a * x s a = 0 := by
  rw [IsSoKkt]

/-- Feasibility of a UE KKT tuple. -/
theorem IsUeKkt.feasible {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} (h : IsUeKkt N d f x τ) : IsFeasibleFlow N d f x :=
  (isUeKkt_iff.mp h).1

/-- Nonnegativity of UE reduced costs in a UE KKT tuple. -/
theorem IsUeKkt.reducedCost_nonneg {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} (h : IsUeKkt N d f x τ) (s : ↥N.origins) (a : Arc N.graph) :
    0 ≤ ueReducedCost N f τ s a :=
  ((isUeKkt_iff.mp h).2 s a).1

/-- Complementarity of UE reduced costs and flows in a UE KKT tuple. -/
theorem IsUeKkt.comp_slack {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} (h : IsUeKkt N d f x τ) (s : ↥N.origins) (a : Arc N.graph) :
    ueReducedCost N f τ s a * x s a = 0 :=
  ((isUeKkt_iff.mp h).2 s a).2

/-- Feasibility of an SO KKT tuple. -/
theorem IsSoKkt.feasible {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} (h : IsSoKkt N d f x τ) : IsFeasibleFlow N d f x :=
  (isSoKkt_iff.mp h).1

/-- Nonnegativity of SO reduced costs in an SO KKT tuple. -/
theorem IsSoKkt.reducedCost_nonneg {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} (h : IsSoKkt N d f x τ) (s : ↥N.origins) (a : Arc N.graph) :
    0 ≤ soReducedCost N f τ s a :=
  ((isSoKkt_iff.mp h).2 s a).1

/-- Complementarity of SO reduced costs and flows in an SO KKT tuple. -/
theorem IsSoKkt.comp_slack {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    {τ : ↥N.origins → V → ℝ} (h : IsSoKkt N d f x τ) (s : ↥N.origins) (a : Arc N.graph) :
    soReducedCost N f τ s a * x s a = 0 :=
  ((isSoKkt_iff.mp h).2 s a).2

/-- Feasibility of a UE MINLP tuple `(d, f, x, τ, y)` for Big-$M$ bounds `Mval`, `Nval`
(`eq:minlp-ref:ue`). -/
def IsUeMinlp (N : TrafficNetwork V)
    (Mval Nval : ↥N.origins → Arc N.graph → ℝ)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → V → ℝ)
    (y : ↥N.origins → Arc N.graph → ℝ) : Prop :=
  d ∈ N.uncertainty ∧
    IsFeasibleFlow N d f x ∧
    (∀ s a, Optimization.IsBinary (y s a)) ∧
    (∀ s a, 0 ≤ ueReducedCost N f τ s a ∧ ueReducedCost N f τ s a ≤ Mval s a * (1 - y s a)) ∧
    (∀ s a, x s a ≤ Nval s a * y s a)

/-- Feasibility of an SO MINLP tuple `(d, f, x, τ, y)` for Big-$M$ bounds `Mval`, `Nval`
(`eq:minlp-ref:so`). -/
def IsSoMinlp (N : TrafficNetwork V)
    (Mval Nval : ↥N.origins → Arc N.graph → ℝ)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → V → ℝ)
    (y : ↥N.origins → Arc N.graph → ℝ) : Prop :=
  d ∈ N.uncertainty ∧
    IsFeasibleFlow N d f x ∧
    (∀ s a, Optimization.IsBinary (y s a)) ∧
    (∀ s a, 0 ≤ soReducedCost N f τ s a ∧ soReducedCost N f τ s a ≤ Mval s a * (1 - y s a)) ∧
    (∀ s a, x s a ≤ Nval s a * y s a)

/-- Equivalence characterization of `IsUeMinlp`. -/
@[simp, grind =] lemma isUeMinlp_iff {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} :
    IsUeMinlp N Mval Nval d f x τ y ↔
      d ∈ N.uncertainty ∧
        IsFeasibleFlow N d f x ∧
        (∀ s a, Optimization.IsBinary (y s a)) ∧
        (∀ s a, 0 ≤ ueReducedCost N f τ s a ∧
          ueReducedCost N f τ s a ≤ Mval s a * (1 - y s a)) ∧
        (∀ s a, x s a ≤ Nval s a * y s a) := by
  rw [IsUeMinlp]

/-- Equivalence characterization of `IsSoMinlp`. -/
@[simp, grind =] lemma isSoMinlp_iff {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} :
    IsSoMinlp N Mval Nval d f x τ y ↔
      d ∈ N.uncertainty ∧
        IsFeasibleFlow N d f x ∧
        (∀ s a, Optimization.IsBinary (y s a)) ∧
        (∀ s a, 0 ≤ soReducedCost N f τ s a ∧
          soReducedCost N f τ s a ≤ Mval s a * (1 - y s a)) ∧
        (∀ s a, x s a ≤ Nval s a * y s a) := by
  rw [IsSoMinlp]

/-- Demand realization in a feasible UE MINLP point lies in `N.uncertainty`. -/
theorem IsUeMinlp.mem_uncertainty {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlp N Mval Nval d f x τ y) :
    d ∈ N.uncertainty := (isUeMinlp_iff.mp h).1

/-- Flow feasibility of a UE MINLP point. -/
theorem IsUeMinlp.feasible {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlp N Mval Nval d f x τ y) :
    IsFeasibleFlow N d f x := (isUeMinlp_iff.mp h).2.1

/-- Binary integrality of `y` in a UE MINLP point. -/
theorem IsUeMinlp.binary {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) : Optimization.IsBinary (y s a) :=
  (isUeMinlp_iff.mp h).2.2.1 s a

/-- Nonnegativity of UE reduced cost in a UE MINLP point. -/
theorem IsUeMinlp.reducedCost_nonneg {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) : 0 ≤ ueReducedCost N f τ s a :=
  ((isUeMinlp_iff.mp h).2.2.2.1 s a).1

/-- Big-$M$ reduced-cost upper bound in a UE MINLP point. -/
theorem IsUeMinlp.reducedCost_le {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) :
    ueReducedCost N f τ s a ≤ Mval s a * (1 - y s a) :=
  ((isUeMinlp_iff.mp h).2.2.2.1 s a).2

/-- Big-$M$ flow upper bound in a UE MINLP point. -/
theorem IsUeMinlp.comFlow_le {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) : x s a ≤ Nval s a * y s a :=
  (isUeMinlp_iff.mp h).2.2.2.2 s a

/-- Demand realization in a feasible SO MINLP point lies in `N.uncertainty`. -/
theorem IsSoMinlp.mem_uncertainty {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlp N Mval Nval d f x τ y) :
    d ∈ N.uncertainty := (isSoMinlp_iff.mp h).1

/-- Flow feasibility of an SO MINLP point. -/
theorem IsSoMinlp.feasible {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlp N Mval Nval d f x τ y) :
    IsFeasibleFlow N d f x := (isSoMinlp_iff.mp h).2.1

/-- Binary integrality of `y` in an SO MINLP point. -/
theorem IsSoMinlp.binary {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) : Optimization.IsBinary (y s a) :=
  (isSoMinlp_iff.mp h).2.2.1 s a

/-- Nonnegativity of SO reduced cost in an SO MINLP point. -/
theorem IsSoMinlp.reducedCost_nonneg {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) : 0 ≤ soReducedCost N f τ s a :=
  ((isSoMinlp_iff.mp h).2.2.2.1 s a).1

/-- Big-$M$ reduced-cost upper bound in an SO MINLP point. -/
theorem IsSoMinlp.reducedCost_le {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) :
    soReducedCost N f τ s a ≤ Mval s a * (1 - y s a) :=
  ((isSoMinlp_iff.mp h).2.2.2.1 s a).2

/-- Big-$M$ flow upper bound in an SO MINLP point. -/
theorem IsSoMinlp.comFlow_le {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlp N Mval Nval d f x τ y)
    (s : ↥N.origins) (a : Arc N.graph) : x s a ≤ Nval s a * y s a :=
  (isSoMinlp_iff.mp h).2.2.2.2 s a

/-- Optimality in the UE Big-$M$ MINLP reformulation (`eq:minlp-ref:ue`). -/
def IsUeMinlpOptimal (N : TrafficNetwork V)
    (Mval Nval : ↥N.origins → Arc N.graph → ℝ)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → V → ℝ)
    (y : ↥N.origins → Arc N.graph → ℝ) : Prop :=
  IsUeMinlp N Mval Nval d f x τ y ∧
    ∀ d' f' x' τ' y', IsUeMinlp N Mval Nval d' f' x' τ' y' → N.latency f' ≤ N.latency f

/-- Optimality in the SO Big-$M$ MINLP reformulation (`eq:minlp-ref:so`). -/
def IsSoMinlpOptimal (N : TrafficNetwork V)
    (Mval Nval : ↥N.origins → Arc N.graph → ℝ)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → V → ℝ)
    (y : ↥N.origins → Arc N.graph → ℝ) : Prop :=
  IsSoMinlp N Mval Nval d f x τ y ∧
    ∀ d' f' x' τ' y', IsSoMinlp N Mval Nval d' f' x' τ' y' → N.latency f' ≤ N.latency f

/-- Equivalence characterization of `IsUeMinlpOptimal`. -/
@[simp, grind =] lemma isUeMinlpOptimal_iff {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} :
    IsUeMinlpOptimal N Mval Nval d f x τ y ↔
      IsUeMinlp N Mval Nval d f x τ y ∧
        ∀ d' f' x' τ' y', IsUeMinlp N Mval Nval d' f' x' τ' y' →
          N.latency f' ≤ N.latency f := by
  rw [IsUeMinlpOptimal]

/-- Equivalence characterization of `IsSoMinlpOptimal`. -/
@[simp, grind =] lemma isSoMinlpOptimal_iff {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} :
    IsSoMinlpOptimal N Mval Nval d f x τ y ↔
      IsSoMinlp N Mval Nval d f x τ y ∧
        ∀ d' f' x' τ' y', IsSoMinlp N Mval Nval d' f' x' τ' y' →
          N.latency f' ≤ N.latency f := by
  rw [IsSoMinlpOptimal]

/-- Feasibility projection from `IsUeMinlpOptimal`. -/
theorem IsUeMinlpOptimal.minlp {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlpOptimal N Mval Nval d f x τ y) :
    IsUeMinlp N Mval Nval d f x τ y := (isUeMinlpOptimal_iff.mp h).1

/-- Optimality projection from `IsUeMinlpOptimal`. -/
theorem IsUeMinlpOptimal.le_latency {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsUeMinlpOptimal N Mval Nval d f x τ y)
    {d' : ↥N.commodities → ℝ} {f' : Arc N.graph → ℝ} {x' : ↥N.origins → Arc N.graph → ℝ}
    {τ' : ↥N.origins → V → ℝ} {y' : ↥N.origins → Arc N.graph → ℝ}
    (h' : IsUeMinlp N Mval Nval d' f' x' τ' y') : N.latency f' ≤ N.latency f :=
  (isUeMinlpOptimal_iff.mp h).2 d' f' x' τ' y' h'

/-- Feasibility projection from `IsSoMinlpOptimal`. -/
theorem IsSoMinlpOptimal.minlp {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlpOptimal N Mval Nval d f x τ y) :
    IsSoMinlp N Mval Nval d f x τ y := (isSoMinlpOptimal_iff.mp h).1

/-- Optimality projection from `IsSoMinlpOptimal`. -/
theorem IsSoMinlpOptimal.le_latency {N : TrafficNetwork V}
    {Mval Nval : ↥N.origins → Arc N.graph → ℝ} {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    {y : ↥N.origins → Arc N.graph → ℝ} (h : IsSoMinlpOptimal N Mval Nval d f x τ y)
    {d' : ↥N.commodities → ℝ} {f' : Arc N.graph → ℝ} {x' : ↥N.origins → Arc N.graph → ℝ}
    {τ' : ↥N.origins → V → ℝ} {y' : ↥N.origins → Arc N.graph → ℝ}
    (h' : IsSoMinlp N Mval Nval d' f' x' τ' y') : N.latency f' ≤ N.latency f :=
  (isSoMinlpOptimal_iff.mp h).2 d' f' x' τ' y' h'

end KktAndMinlp

end Papers.arxiv_2608_18708
