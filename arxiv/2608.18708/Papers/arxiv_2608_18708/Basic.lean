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

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Combinatorics.Network.Excess


/-!
# Core Network and Flow Conservation Definitions

This module defines the multi-commodity traffic network carrier, standing assumptions on network
connectivity, demand uncertainty, latency, and travel costs, as well as source-aggregated arc flows,
net node demands, and flow conservation.

## Main declarations

- `Papers.arxiv_2608_18708.Arc`, `Papers.arxiv_2608_18708.arcEquivArcSet`,
  `Papers.arxiv_2608_18708.TrafficNetwork`: multi-commodity directed network with
  origin/destination sets, commodity set `K ⊆ S × T`, demand uncertainty set `𝒰`, latency `L`,
  and separable arc costs `c_a`.
- `Papers.arxiv_2608_18708.IsCommodityConnected`,
  `Papers.arxiv_2608_18708.HasUncertaintyAssumptions`,
  `Papers.arxiv_2608_18708.HasContinuousLatency`,
  `Papers.arxiv_2608_18708.HasRegularCosts`: standing assumptions on `G`, `𝒰`, `L`, and `c_a`.
- `Papers.arxiv_2608_18708.toAssignment`, `Papers.arxiv_2608_18708.netDemand`,
  `Papers.arxiv_2608_18708.outFlow`, `Papers.arxiv_2608_18708.inFlow`,
  `Papers.arxiv_2608_18708.IsFeasibleFlow`.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `problem-statement.tex`: `\label{as:graph}`,
  and `\label{as:cont-cost}`.

## Formalization Notes

None (defines `netDemand` via explicit source-outgoing minus sink-incoming commodity sums so flow
conservation remains balanced even when `s_k = t_k`, coinciding with the piecewise formula whenever
every commodity has distinct origin and destination).
-/

public section

namespace Papers.arxiv_2608_18708

open Finset Relation

section NetworkAndAssumptions
variable {V : Type*}

/-- The subtype of directed arcs `a = (i, j) ∈ A ⊆ V × V` of a digraph `G`. -/
abbrev Arc (G : Digraph V) : Type _ := {p : V × V // G.Adj p.1 p.2}

/-- Canonical equivalence between `Arc G` and `↥G.arcSet`. -/
def arcEquivArcSet (G : Digraph V) : Arc G ≃ ↥G.arcSet where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `arcEquivArcSet` on an arc `a : Arc G`. -/
@[simp] lemma arcEquivArcSet_apply_coe (G : Digraph V) (a : Arc G) :
    ((arcEquivArcSet G a : ↥G.arcSet) : V × V) = a.1 := by
  rw [arcEquivArcSet]; rfl

/-- A multi-commodity traffic network `G = (V, A)` equipped with origin nodes `S ⊆ V`, destination
nodes `T ⊆ V`, origin-destination commodities `K ⊆ S × T`, a demand uncertainty set `𝒰 ⊆ ℝ^{|K|}`,
a network latency function `L : ℝ^{|A|} → ℝ`, and separable arc travel cost functions
`c_a : ℝ → ℝ`. -/
@[ext]
structure TrafficNetwork (V : Type*) where
  /-- The underlying directed graph `G = (V, A)`. -/
  graph : Digraph V
  /-- The finite set of origin nodes `S ⊆ V`. -/
  origins : Finset V
  /-- The finite set of destination nodes `T ⊆ V`. -/
  destinations : Finset V
  /-- The finite set of origin-destination commodities `K ⊆ S × T`. -/
  commodities : Finset (V × V)
  /-- Every commodity `(s, t) ∈ K` has `s ∈ S` and `t ∈ T`. -/
  commodities_subset : ∀ ⦃k : V × V⦄, k ∈ commodities → k.1 ∈ origins ∧ k.2 ∈ destinations
  /-- The demand uncertainty set `𝒰 ⊆ ℝ^{|K|}`. -/
  uncertainty : Set (↥commodities → ℝ)
  /-- The network latency function `L : ℝ^{|A|} → ℝ`. -/
  latency : (Arc graph → ℝ) → ℝ
  /-- Separable arc travel cost functions `c_a : ℝ → ℝ` for each arc `a ∈ A`. -/
  cost : Arc graph → ℝ → ℝ

/-- For every commodity `k = (s_k, t_k) ∈ K`, there exists at least one dipath from `s_k` to `t_k`
in `G` (`as:graph`). -/
def IsCommodityConnected (N : TrafficNetwork V) : Prop :=
  ∀ k ∈ N.commodities, ReflTransGen N.graph.Adj k.1 k.2

/-- Definitional unfolding of `IsCommodityConnected`. -/
lemma isCommodityConnected_def (N : TrafficNetwork V) :
    IsCommodityConnected N = ∀ k ∈ N.commodities, ReflTransGen N.graph.Adj k.1 k.2 := by
  rw [IsCommodityConnected]

/-- Characterization of `IsCommodityConnected` via `ReflTransGen N.graph.Adj`. -/
@[simp, grind =] lemma isCommodityConnected_iff {N : TrafficNetwork V} :
    IsCommodityConnected N ↔ ∀ k ∈ N.commodities, ReflTransGen N.graph.Adj k.1 k.2 := by
  rw [IsCommodityConnected]

/-- Characterization of `IsCommodityConnected` via nonempty `TauCeti.ArrowWalk`. -/
theorem isCommodityConnected_iff_nonempty_arrowWalk {N : TrafficNetwork V} :
    IsCommodityConnected N ↔
      ∀ k ∈ N.commodities, Nonempty (TauCeti.ArrowWalk N.graph.AdjHom k.1 k.2) := by
  simp [Digraph.nonempty_arrowWalk_iff_reflTransGen]

/-- The uncertainty set `𝒰 ⊆ ℝ^{|K|}` is non-empty, convex, compact, and contained in the
nonnegative orthant (`as:uncertainty-set`). -/
def HasUncertaintyAssumptions (N : TrafficNetwork V) : Prop :=
  N.uncertainty.Nonempty ∧ Convex ℝ N.uncertainty ∧ IsCompact N.uncertainty ∧
    ∀ d ∈ N.uncertainty, ∀ k, 0 ≤ d k

/-- Definitional unfolding of `HasUncertaintyAssumptions`. -/
lemma hasUncertaintyAssumptions_def (N : TrafficNetwork V) :
    HasUncertaintyAssumptions N =
      (N.uncertainty.Nonempty ∧ Convex ℝ N.uncertainty ∧ IsCompact N.uncertainty ∧
        ∀ d ∈ N.uncertainty, ∀ k, 0 ≤ d k) := by
  rw [HasUncertaintyAssumptions]

/-- Equivalence characterization of `HasUncertaintyAssumptions`. -/
@[simp, grind =] lemma hasUncertaintyAssumptions_iff {N : TrafficNetwork V} :
    HasUncertaintyAssumptions N ↔
      N.uncertainty.Nonempty ∧ Convex ℝ N.uncertainty ∧ IsCompact N.uncertainty ∧
        ∀ d ∈ N.uncertainty, ∀ k, 0 ≤ d k := by
  rw [HasUncertaintyAssumptions]

/-- Nonemptiness of `N.uncertainty` from `HasUncertaintyAssumptions`. -/
theorem HasUncertaintyAssumptions.nonempty {N : TrafficNetwork V}
    (h : HasUncertaintyAssumptions N) : N.uncertainty.Nonempty :=
  (hasUncertaintyAssumptions_iff.mp h).1

/-- Convexity of `N.uncertainty` from `HasUncertaintyAssumptions`. -/
theorem HasUncertaintyAssumptions.convex {N : TrafficNetwork V}
    (h : HasUncertaintyAssumptions N) : Convex ℝ N.uncertainty :=
  (hasUncertaintyAssumptions_iff.mp h).2.1

/-- Compactness of `N.uncertainty` from `HasUncertaintyAssumptions`. -/
theorem HasUncertaintyAssumptions.isCompact {N : TrafficNetwork V}
    (h : HasUncertaintyAssumptions N) : IsCompact N.uncertainty :=
  (hasUncertaintyAssumptions_iff.mp h).2.2.1

/-- Coordinatewise nonnegativity of demands in `N.uncertainty`. -/
theorem HasUncertaintyAssumptions.nonneg {N : TrafficNetwork V}
    (h : HasUncertaintyAssumptions N) {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty)
    (k : ↥N.commodities) : 0 ≤ d k :=
  (hasUncertaintyAssumptions_iff.mp h).2.2.2 d hd k

/-- The latency function `L` maps the nonnegative orthant `ℝ^{|A|}_{≥ 0}` continuously into
`ℝ_{≥ 0}` (`as:latency-fun`). -/
def HasContinuousLatency (N : TrafficNetwork V) : Prop :=
  ContinuousOn N.latency {f | ∀ a, 0 ≤ f a} ∧ ∀ f, (∀ a, 0 ≤ f a) → 0 ≤ N.latency f

/-- Definitional unfolding of `HasContinuousLatency`. -/
lemma hasContinuousLatency_def (N : TrafficNetwork V) :
    HasContinuousLatency N =
      (ContinuousOn N.latency {f | ∀ a, 0 ≤ f a} ∧ ∀ f, (∀ a, 0 ≤ f a) → 0 ≤ N.latency f) := by
  rw [HasContinuousLatency]

/-- Equivalence characterization of `HasContinuousLatency`. -/
@[simp, grind =] lemma hasContinuousLatency_iff {N : TrafficNetwork V} :
    HasContinuousLatency N ↔
      ContinuousOn N.latency {f | ∀ a, 0 ≤ f a} ∧ ∀ f, (∀ a, 0 ≤ f a) → 0 ≤ N.latency f := by
  rw [HasContinuousLatency]

/-- Continuity of `N.latency` on `{f | ∀ a, 0 ≤ f a}`. -/
theorem HasContinuousLatency.continuousOn {N : TrafficNetwork V} (h : HasContinuousLatency N) :
    ContinuousOn N.latency {f | ∀ a, 0 ≤ f a} :=
  (hasContinuousLatency_iff.mp h).1

/-- Nonnegativity of `N.latency f` for nonnegative `f`. -/
theorem HasContinuousLatency.nonneg {N : TrafficNetwork V} (h : HasContinuousLatency N)
    {f : Arc N.graph → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ N.latency f :=
  (hasContinuousLatency_iff.mp h).2 f hf

/-- Every separable arc travel cost function `c_a : ℝ_{≥ 0} → ℝ_{> 0}` is strictly positive,
convex, non-decreasing, and continuously differentiable on `Set.Ici 0` (`as:cont-cost`). -/
def HasRegularCosts (N : TrafficNetwork V) : Prop :=
  (∀ a, ∀ z ≥ 0, 0 < N.cost a z) ∧
    (∀ a, ConvexOn ℝ (Set.Ici 0) (N.cost a)) ∧
    (∀ a, MonotoneOn (N.cost a) (Set.Ici 0)) ∧
    (∀ a, ContDiffOn ℝ 1 (N.cost a) (Set.Ici 0))

/-- Definitional unfolding of `HasRegularCosts`. -/
lemma hasRegularCosts_def (N : TrafficNetwork V) :
    HasRegularCosts N =
      ((∀ a, ∀ z ≥ 0, 0 < N.cost a z) ∧
        (∀ a, ConvexOn ℝ (Set.Ici 0) (N.cost a)) ∧
        (∀ a, MonotoneOn (N.cost a) (Set.Ici 0)) ∧
        (∀ a, ContDiffOn ℝ 1 (N.cost a) (Set.Ici 0))) := by
  rw [HasRegularCosts]

/-- Equivalence characterization of `HasRegularCosts`. -/
@[simp, grind =] lemma hasRegularCosts_iff {N : TrafficNetwork V} :
    HasRegularCosts N ↔
      (∀ a, ∀ z ≥ 0, 0 < N.cost a z) ∧
        (∀ a, ConvexOn ℝ (Set.Ici 0) (N.cost a)) ∧
        (∀ a, MonotoneOn (N.cost a) (Set.Ici 0)) ∧
        (∀ a, ContDiffOn ℝ 1 (N.cost a) (Set.Ici 0)) := by
  rw [HasRegularCosts]

/-- Strict positivity of `N.cost a z` for `0 ≤ z`. -/
theorem HasRegularCosts.pos {N : TrafficNetwork V} (h : HasRegularCosts N)
    (a : Arc N.graph) {z : ℝ} (hz : 0 ≤ z) : 0 < N.cost a z :=
  (hasRegularCosts_iff.mp h).1 a z hz

/-- Convexity of `N.cost a` on `Set.Ici 0`. -/
theorem HasRegularCosts.convexOn {N : TrafficNetwork V} (h : HasRegularCosts N)
    (a : Arc N.graph) : ConvexOn ℝ (Set.Ici 0) (N.cost a) :=
  (hasRegularCosts_iff.mp h).2.1 a

/-- Monotonicity of `N.cost a` on `Set.Ici 0`. -/
theorem HasRegularCosts.monotoneOn {N : TrafficNetwork V} (h : HasRegularCosts N)
    (a : Arc N.graph) : MonotoneOn (N.cost a) (Set.Ici 0) :=
  (hasRegularCosts_iff.mp h).2.2.1 a

/-- Continuous differentiability (`C^1`) of `N.cost a` on `Set.Ici 0`. -/
theorem HasRegularCosts.contDiffOn {N : TrafficNetwork V} (h : HasRegularCosts N)
    (a : Arc N.graph) : ContDiffOn ℝ 1 (N.cost a) (Set.Ici 0) :=
  (hasRegularCosts_iff.mp h).2.2.2 a

end NetworkAndAssumptions

section AssignmentsAndDemands
variable {V : Type*}

/-- Canonical `TauCeti.Assignment` on `G.AdjHom` associated with an arc vector `g : Arc G → ℝ`. -/
@[expose]
def toAssignment (G : Digraph V) (g : Arc G → ℝ) : TauCeti.Assignment G.AdjHom ℝ :=
  fun {u v} e ↦ g ⟨(u, v), e.down⟩

/-- Definitional unfolding of `toAssignment`. -/
lemma toAssignment_def (G : Digraph V) (g : Arc G → ℝ) :
    toAssignment G g = fun {u v} e ↦ g ⟨(u, v), e.down⟩ := rfl

/-- Evaluation of `toAssignment G g` on an arrow `e : G.AdjHom u v`. -/
@[simp, grind =] lemma toAssignment_apply (G : Digraph V) (g : Arc G → ℝ) {u v : V}
    (e : G.AdjHom u v) : toAssignment G g e = g ⟨(u, v), e.down⟩ := rfl

/-- Nonnegativity equivalence between `toAssignment G g` and coordinatewise nonnegativity of `g`.
-/
theorem nonneg_toAssignment_iff {G : Digraph V} {g : Arc G → ℝ} :
    0 ≤ toAssignment G g ↔ ∀ a, 0 ≤ g a :=
  ⟨fun h a ↦ by simpa [toAssignment_apply] using h a.1.1 a.1.2 ⟨a.2⟩,
    fun h _ _ e ↦ by rw [toAssignment_apply]; exact h _⟩

/-- Positive-reachability along `toAssignment G g` corresponds to a positive-flow dipath in `G`. -/
theorem positiveReachable_toAssignment_iff {G : Digraph V} {g : Arc G → ℝ} {s t : V} :
    TauCeti.PositiveReachable (toAssignment G g) s t ↔
      ∃ p : TauCeti.ArrowWalk G.AdjHom s t,
        ∀ a ∈ p.arrows, 0 < g ⟨(a.1, a.2.1), a.2.2.down⟩ := by
  simp [TauCeti.positiveReachable_def]

/-- Acyclicity of `toAssignment G g` means no directed simple cycle carries strictly positive flow
on all its arcs. -/
theorem isAcyclic_toAssignment_iff {G : Digraph V} {g : Arc G → ℝ} :
    (toAssignment G g).IsAcyclic ↔
      ∀ ⦃v : V⦄ (c : TauCeti.ArrowWalk G.AdjHom v v), c.IsCycle →
        ¬ ∀ a ∈ c.arrows, 0 < g ⟨(a.1, a.2.1), a.2.2.down⟩ := by
  simp [TauCeti.Assignment.isAcyclic_def]

section NetDemand
variable [DecidableEq V]

/-- Net demand `d^s_v` at node `v` for origin `s`: positive aggregate supply at `v = s`, minus
demand destined for `v` among commodities originating at `s`. -/
def netDemand (N : TrafficNetwork V) (d : ↥N.commodities → ℝ) (s v : V) : ℝ :=
  (if v = s then ∑ k : ↥N.commodities, if k.1.1 = s then d k else 0 else 0) -
    ∑ k : ↥N.commodities, if k.1 = (s, v) then d k else 0

/-- Definitional unfolding of `netDemand`. -/
lemma netDemand_def (N : TrafficNetwork V) (d : ↥N.commodities → ℝ) (s v : V) :
    netDemand N d s v =
      (if v = s then ∑ k : ↥N.commodities, if k.1.1 = s then d k else 0 else 0) -
        ∑ k : ↥N.commodities, if k.1 = (s, v) then d k else 0 := by
  rw [netDemand]

/-- Piecewise characterization of `netDemand N d s v` when commodities have distinct endpoints. -/
theorem netDemand_eq_piecewise (N : TrafficNetwork V) (d : ↥N.commodities → ℝ)
    (hsep : ∀ k ∈ N.commodities, k.1 ≠ k.2) (s v : V) :
    netDemand N d s v =
      if v = s then ∑ k : ↥N.commodities, if k.1.1 = s then d k else 0
      else if h : (s, v) ∈ N.commodities then -d ⟨(s, v), h⟩ else 0 := by
  rw [netDemand_def]
  split_ifs with hvs hsv
  · subst v
    have hzero : ∀ k : ↥N.commodities, (if k.1 = (s, s) then d k else 0) = 0 := by
      intro k
      split_ifs with hks
      · exact False.elim (hsep k.1 k.2 (by simp [hks]))
      · rfl
    simp [hzero]
  · have hsum : (∑ k : ↥N.commodities, if k.1 = (s, v) then d k else 0) = d ⟨(s, v), hsv⟩ := by
      have hite : ∀ k : ↥N.commodities,
          (if k.1 = (s, v) then d k else 0) = if k = ⟨(s, v), hsv⟩ then d k else 0 := by
        intro k
        by_cases hk : k.1 = (s, v)
        · have : k = ⟨(s, v), hsv⟩ := Subtype.ext hk
          simp [this]
        · have : k ≠ ⟨(s, v), hsv⟩ := fun h ↦ hk (congrArg Subtype.val h)
          simp [hk, this]
      simp [hite]
    rw [hsum, zero_sub]
  · have hzero : ∀ k : ↥N.commodities, (if k.1 = (s, v) then d k else 0) = 0 := by
      intro k
      split_ifs with hk
      · exact False.elim (hsv (hk ▸ k.2))
      · rfl
    simp [hzero]

/-- For non-origin vertices `v ≠ s` under nonnegative demand `0 ≤ d`, `netDemand N d s v ≤ 0`. -/
theorem netDemand_nonpos_of_ne (N : TrafficNetwork V) {d : ↥N.commodities → ℝ}
    (hd : ∀ k, 0 ≤ d k) {s v : V} (hvs : v ≠ s) : netDemand N d s v ≤ 0 := by
  rw [netDemand_def]
  simp only [hvs, ↓reduceIte, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hd k; exact le_rfl]

/-- Sum of `netDemand N d s v` over all vertices `v : V` vanishes identically. -/
@[simp] theorem sum_netDemand [Fintype V] (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) (s : V) :
    ∑ v : V, netDemand N d s v = 0 := by
  simp only [netDemand_def, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Finset.sum_comm]
  have hterm : ∀ k : ↥N.commodities,
      (∑ v : V, if k.1 = (s, v) then d k else 0) = if k.1.1 = s then d k else 0 := by
    intro k
    have hsplit : ∀ v : V, (if k.1 = (s, v) then d k else 0) =
        if k.1.1 = s then (if k.1.2 = v then d k else 0) else 0 := by
      intro v
      rcases k with ⟨⟨u, w⟩, _⟩
      by_cases hu : u = s <;> by_cases hw : w = v <;> simp [hu, hw]
    simp_rw [hsplit]
    split_ifs <;> simp
  simp_rw [hterm, sub_self]

end NetDemand
end AssignmentsAndDemands

section FlowConservation
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total flow leaving vertex `v` under arc flow `g : Arc G → ℝ`. -/
noncomputable def outFlow (G : Digraph V) (g : Arc G → ℝ) (v : V) : ℝ := by
  classical exact ∑ a : Arc G, if a.1.1 = v then g a else 0

/-- Total flow entering vertex `v` under arc flow `g : Arc G → ℝ`. -/
noncomputable def inFlow (G : Digraph V) (g : Arc G → ℝ) (v : V) : ℝ := by
  classical exact ∑ a : Arc G, if a.1.2 = v then g a else 0

/-- Definitional unfolding of `outFlow` when `G.Adj` is decidable. -/
lemma outFlow_def (G : Digraph V) [DecidableRel G.Adj] (g : Arc G → ℝ) (v : V) :
    outFlow G g v = ∑ a : Arc G, if a.1.1 = v then g a else 0 := by
  rw [outFlow]; convert rfl

/-- Definitional unfolding of `inFlow` when `G.Adj` is decidable. -/
lemma inFlow_def (G : Digraph V) [DecidableRel G.Adj] (g : Arc G → ℝ) (v : V) :
    inFlow G g v = ∑ a : Arc G, if a.1.2 = v then g a else 0 := by
  rw [inFlow]; convert rfl

/-- Outgoing flow at `v` expressed via `G.AdjHom` arrows. -/
theorem outFlow_eq_sum_adjHom (G : Digraph V) [DecidableRel G.Adj] (g : Arc G → ℝ) (v : V) :
    outFlow G g v = ∑ w : V, ∑ e : G.AdjHom v w, toAssignment G g e := by
  rw [outFlow_def]
  let eEquiv : Arc G ≃ Σ u w : V, G.AdjHom u w := (Digraph.sigmaAdjHomEquiv G).symm
  rw [← Equiv.sum_comp eEquiv.symm]
  have hpair : ∀ u w (e : G.AdjHom u w),
      eEquiv.symm ⟨u, w, e⟩ = (⟨(u, w), e.down⟩ : Arc G) :=
    fun u w e ↦ Subtype.ext (Digraph.sigmaAdjHomEquiv_apply_coe ⟨u, w, e⟩)
  simp only [Fintype.sum_sigma, hpair, toAssignment_apply]
  have hite : ∀ u : V, (∑ w : V, ∑ e : G.AdjHom u w, if u = v then g ⟨(u, w), e.down⟩ else 0) =
      if u = v then ∑ w : V, ∑ e : G.AdjHom u w, g ⟨(u, w), e.down⟩ else 0 := by
    intro u; split_ifs <;> simp
  simp_rw [hite]
  simp

/-- Incoming flow at `v` expressed via `G.AdjHom` arrows. -/
theorem inFlow_eq_sum_adjHom (G : Digraph V) [DecidableRel G.Adj] (g : Arc G → ℝ) (v : V) :
    inFlow G g v = ∑ w : V, ∑ e : G.AdjHom w v, toAssignment G g e := by
  rw [inFlow_def]
  let eEquiv : Arc G ≃ Σ u w : V, G.AdjHom u w := (Digraph.sigmaAdjHomEquiv G).symm
  rw [← Equiv.sum_comp eEquiv.symm]
  have hpair : ∀ u w (e : G.AdjHom u w),
      eEquiv.symm ⟨u, w, e⟩ = (⟨(u, w), e.down⟩ : Arc G) :=
    fun u w e ↦ Subtype.ext (Digraph.sigmaAdjHomEquiv_apply_coe ⟨u, w, e⟩)
  simp only [Fintype.sum_sigma, hpair, toAssignment_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hite : ∀ w : V, (∑ e : G.AdjHom u w, if w = v then g ⟨(u, w), e.down⟩ else 0) =
      if w = v then ∑ e : G.AdjHom u w, g ⟨(u, w), e.down⟩ else 0 := by
    intro w; split_ifs <;> simp
  simp_rw [hite]
  simp

/-- Outgoing minus incoming flow at `v` equals `-TauCeti.excessAt (toAssignment G g) v`. -/
theorem outFlow_sub_inFlow_eq_neg_excessAt (G : Digraph V) [DecidableRel G.Adj]
    (g : Arc G → ℝ) (v : V) :
    outFlow G g v - inFlow G g v = -TauCeti.excessAt (toAssignment G g) v := by
  rw [outFlow_eq_sum_adjHom, inFlow_eq_sum_adjHom, TauCeti.excessAt_def]
  ring

/-- Feasibility of aggregate flow `f` and source-aggregated commodity flows `x` for demand `d`
(`eq:comflow-to-flow`, `eq:flow-conservation`, and nonnegativity). -/
def IsFeasibleFlow (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧
    (∀ s a, 0 ≤ x s a) ∧
    (∀ a, f a = ∑ s : ↥N.origins, x s a) ∧
    ∀ s : ↥N.origins, ∀ v : V,
      outFlow N.graph (x s) v - inFlow N.graph (x s) v = netDemand N d s.1 v

/-- Definitional unfolding of `IsFeasibleFlow`. -/
lemma isFeasibleFlow_def (N : TrafficNetwork V)
    (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
    (x : ↥N.origins → Arc N.graph → ℝ) :
    IsFeasibleFlow N d f x =
      ((∀ a, 0 ≤ f a) ∧
        (∀ s a, 0 ≤ x s a) ∧
        (∀ a, f a = ∑ s : ↥N.origins, x s a) ∧
        ∀ s : ↥N.origins, ∀ v : V,
          outFlow N.graph (x s) v - inFlow N.graph (x s) v = netDemand N d s.1 v) := by
  rw [IsFeasibleFlow]

/-- Equivalence characterization of `IsFeasibleFlow`. -/
@[simp, grind =] lemma isFeasibleFlow_iff {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ} :
    IsFeasibleFlow N d f x ↔
      (∀ a, 0 ≤ f a) ∧
        (∀ s a, 0 ≤ x s a) ∧
        (∀ a, f a = ∑ s : ↥N.origins, x s a) ∧
        ∀ s : ↥N.origins, ∀ v : V,
          outFlow N.graph (x s) v - inFlow N.graph (x s) v = netDemand N d s.1 v := by
  rw [IsFeasibleFlow]

/-- Aggregate arc flows in a feasible flow are nonnegative. -/
theorem IsFeasibleFlow.arcFlow_nonneg {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsFeasibleFlow N d f x) (a : Arc N.graph) : 0 ≤ f a :=
  (isFeasibleFlow_iff.mp h).1 a

/-- Origin-aggregated commodity flows in a feasible flow are nonnegative. -/
theorem IsFeasibleFlow.comFlow_nonneg {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsFeasibleFlow N d f x) (s : ↥N.origins) (a : Arc N.graph) : 0 ≤ x s a :=
  (isFeasibleFlow_iff.mp h).2.1 s a

/-- Aggregate arc flow equals the sum of origin flows in a feasible flow. -/
theorem IsFeasibleFlow.flow_eq_sum {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsFeasibleFlow N d f x) (a : Arc N.graph) : f a = ∑ s : ↥N.origins, x s a :=
  (isFeasibleFlow_iff.mp h).2.2.1 a

/-- Flow conservation at every vertex `v` and origin `s` in a feasible flow. -/
theorem IsFeasibleFlow.flow_conservation {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsFeasibleFlow N d f x) (s : ↥N.origins) (v : V) :
    outFlow N.graph (x s) v - inFlow N.graph (x s) v = netDemand N d s.1 v :=
  (isFeasibleFlow_iff.mp h).2.2.2 s v

/-- `TauCeti.excessAt` characterization of flow conservation for `toAssignment N.graph (x s)`. -/
theorem IsFeasibleFlow.excessAt_eq_neg_netDemand {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (h : IsFeasibleFlow N d f x) [DecidableRel N.graph.Adj] (s : ↥N.origins) (v : V) :
    TauCeti.excessAt (toAssignment N.graph (x s)) v = -netDemand N d s.1 v := by
  have hcons := h.flow_conservation s v
  rw [outFlow_sub_inFlow_eq_neg_excessAt] at hcons
  exact neg_eq_iff_eq_neg.mp hcons

end FlowConservation

end Papers.arxiv_2608_18708
