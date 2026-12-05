module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for High-Dimensional Geometric Spanners (`arXiv:2608.08706`)

This module defines the shared mathematical objects used across the formalization of
Robert Krauthgamer and Nir Petruschka, *"Towards Lower Bounds for Geometric Spanners in High
Dimension"* (`arXiv:2608.08706`):

* Walk weights (`walkWeight`) and weighted graph distances (`weightedDist`) on `SimpleGraph`.
* Geometric `t`-spanners (`IsGeometricSpanner`), `h`-hop `t`-spanners (`IsHopGeometricSpanner`),
  and non-metric Steiner `h`-hop `t`-spanners (`IsSteinerHopSpanner`) (`main.tex` §1).
* Question 1.1 (`SparseEuclideanSpannerQuestion`).
* Metric `r`-nets (`IsMetricNet`, `IsMetricNetIn`) and greedy existence on
  finite metric spaces (`exists_isMetricNetIn_finset`).
* Aspect ratio (`minPosDist`, `maxDist`, `aspectRatio`, `main.tex` §4).
* The `d`-dimensional Hamming cube embedded in `ℓ_p^d` (`hypercubeEmbed`, `hammingCubeSet`,
  `hammingCubeEquiv`) and exact `ℓ_1`/`ℓ_p` distance identities (`main.tex` §2, Remark 3.2).
* Locality-sensitive hash families (`IsLSHFamily`).
* Capped probabilistic decompositions (`IsCappedDecomp`, `AdmitsCappedDecomp`, Definition 4.4).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_08706

/-! ### 1. Walk Weights and Weighted Graph Distances -/

section WalkWeight

variable {V : Type*}

/-- Total weight of a walk in `G` with respect to an edge-weight function `w : V → V → ℝ`. -/
def walkWeight {G : SimpleGraph V} (w : V → V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w u v + walkWeight w p

/-- Weight of the empty walk is zero. -/
@[simp]
lemma walkWeight_nil {G : SimpleGraph V} (w : V → V → ℝ) (u : V) :
    walkWeight w (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  simp [walkWeight]

/-- Weight of a `cons` walk adds the leading edge weight. -/
@[simp]
lemma walkWeight_cons {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    walkWeight w (SimpleGraph.Walk.cons h p) = w u v + walkWeight w p := by
  simp [walkWeight]

/-- Weight of a concatenated walk equals the sum of weights. -/
@[simp]
lemma walkWeight_append {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Reversing a walk preserves its weight when `w` is symmetric. -/
lemma walkWeight_reverse {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkWeight_append, walkWeight_cons, walkWeight_nil,
      add_zero, ih, hw]
    ring

/-- Walks have nonnegative weight when edge weights are nonnegative. -/
lemma walkWeight_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    0 ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih => exact add_nonneg (hw _ _) ih

/-- Mapping a walk along a graph inclusion preserves its weight. -/
@[simp]
lemma walkWeight_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ)
    {u v : V} (p : H.Walk u v) :
    walkWeight w (p.mapLe hHG) = walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- Mapping a walk along a graph homomorphism pulls back the edge weight. -/
lemma walkWeight_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (w : W → W → ℝ) {u v : V} (p : G.Walk u v) :
    walkWeight w (p.map f) = walkWeight (fun x y ↦ w (f x) (f y)) p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- Weight of a walk with constant weight `c` equals `p.length * c`. -/
lemma walkWeight_const {G : SimpleGraph V} (c : ℝ) {u v : V} (p : G.Walk u v) :
    walkWeight (fun _ _ ↦ c) p = (p.length : ℝ) * c := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkWeight_cons, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- Scaling edge weights scales walk weights. -/
lemma walkWeight_smul {G : SimpleGraph V} (c : ℝ) (w : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    walkWeight (fun x y ↦ c * w x y) p = c * walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, mul_add]

/-- Monotonicity of walk weight in the weight function. -/
lemma walkWeight_mono {G : SimpleGraph V} {w₁ w₂ : V → V → ℝ}
    (h : ∀ ⦃x y⦄, G.Adj x y → w₁ x y ≤ w₂ x y) {u v : V} (p : G.Walk u v) :
    walkWeight w₁ p ≤ walkWeight w₂ p := by
  induction p with
  | nil => simp
  | cons hadj p ih => exact add_le_add (h hadj) ih

/-- Lower bound on walk weight when every edge has weight at least `r`. -/
lemma length_mul_le_walkWeight {G : SimpleGraph V} {w : V → V → ℝ} {r : ℝ}
    (hr : ∀ ⦃x y⦄, G.Adj x y → r ≤ w x y) {u v : V} (p : G.Walk u v) :
    (p.length : ℝ) * r ≤ walkWeight w p := by
  calc
    (p.length : ℝ) * r = walkWeight (fun _ _ ↦ r) p := (walkWeight_const r p).symm
    _ ≤ walkWeight w p := walkWeight_mono hr p

/-- Shortening a walk via `dropUntil` does not increase nonnegative walk weight. -/
lemma walkWeight_dropUntil_le {G : SimpleGraph V} [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) {u v x : V} (p : G.Walk u v) (hx : x ∈ p.support) :
    walkWeight w (p.dropUntil x hx) ≤ walkWeight w p := by
  have hspec := SimpleGraph.Walk.take_spec p hx
  have hadd : walkWeight w (p.takeUntil x hx) + walkWeight w (p.dropUntil x hx) =
      walkWeight w p := by
    rw [← walkWeight_append, hspec]
  linarith [walkWeight_nonneg hw (p.takeUntil x hx)]

/-- Bypassing cycles (`Walk.bypass`) does not increase nonnegative walk weight. -/
lemma walkWeight_bypass_le {G : SimpleGraph V} [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    walkWeight w p.bypass ≤ walkWeight w p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hmem
    · calc
        walkWeight w (p.bypass.dropUntil _ hmem)
            ≤ walkWeight w p.bypass := walkWeight_dropUntil_le hw p.bypass hmem
        _ ≤ walkWeight w p := ih
        _ ≤ w _ _ + walkWeight w p := le_add_of_nonneg_left (hw _ _)
    · simp only [walkWeight_cons]
      linarith

/-- Every walk between `u` and `v` can be shortened to a simple path with no larger length
or nonnegative weight. -/
theorem exists_isPath_le_of_walk {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.length ≤ p.length ∧ walkWeight w q ≤ walkWeight w p := by
  classical
  exact ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length, walkWeight_bypass_le hw p⟩

/-- Triangle inequality along walks in a pseudo-metric space. -/
theorem dist_le_walkWeight_dist {X : Type*} [PseudoMetricSpace X] {G : SimpleGraph X}
    {u v : X} (p : G.Walk u v) :
    dist u v ≤ walkWeight dist p := by
  induction p with
  | nil => simp
  | @cons x y z _ p ih =>
    simp only [walkWeight_cons]
    linarith [dist_triangle x y z]

/-- Shortest-path weighted distance in `G` with respect to edge weights `w`. -/
noncomputable def weightedDist (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ p : G.Walk u v, walkWeight w p = r}

/-- `weightedDist` is bounded above by the weight of any walk. -/
lemma weightedDist_le_walkWeight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    weightedDist G w u v ≤ walkWeight w p :=
  csInf_le ⟨0, fun _ ⟨q, hq⟩ ↦ hq ▸ walkWeight_nonneg hw q⟩ ⟨p, rfl⟩

/-- `weightedDist` is at least `c` whenever every walk from `u` to `v` has weight at least `c`. -/
lemma le_weightedDist_of_forall {G : SimpleGraph V} {w : V → V → ℝ} {u v : V} {c : ℝ}
    (hr : G.Reachable u v) (hc : ∀ p : G.Walk u v, c ≤ walkWeight w p) :
    c ≤ weightedDist G w u v := by
  obtain ⟨p⟩ := hr
  exact le_csInf ⟨walkWeight w p, p, rfl⟩ (fun _ ⟨q, hq⟩ ↦ hq ▸ hc q)

private lemma finite_path_of_finite [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  have : Fintype V := Fintype.ofFinite V
  refine Finite.of_injective
    (fun p : G.Path u v ↦ (⟨p.val.support, p.property.support_nodup⟩ : {l : List V // l.Nodup})) ?_
  intro p q h
  exact Subtype.ext (SimpleGraph.Walk.ext_support (congrArg Subtype.val h))

/-- In a finite graph with nonnegative weights, `weightedDist` is attained by a simple path. -/
theorem exists_isPath_walkWeight_eq_weightedDist [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ x y, 0 ≤ w x y) {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ walkWeight w p = weightedDist G w u v := by
  classical
  have : Finite (G.Path u v) := finite_path_of_finite G u v
  have : Fintype (G.Path u v) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (G.Path u v)).Nonempty := by
    obtain ⟨p⟩ := hr
    exact ⟨⟨p.bypass, p.bypass_isPath⟩, Finset.mem_univ _⟩
  obtain ⟨q, -, hqmin⟩ :=
    Finset.exists_min_image Finset.univ (fun p : G.Path u v ↦ walkWeight w p.val) hne
  refine ⟨q.val, q.property, le_antisymm ?_ (weightedDist_le_walkWeight hw q.val)⟩
  refine le_weightedDist_of_forall hr fun r ↦ ?_
  obtain ⟨r', hr'path, -, hr'w⟩ := exists_isPath_le_of_walk hw r
  exact (hqmin ⟨r', hr'path⟩ (Finset.mem_univ _)).trans hr'w

end WalkWeight

/-! ### 2. Geometric, Bounded-Hop, and Steiner Spanners -/

section Spanners

/-- A geometric `t`-spanner of a pseudo-metric space `(X, dist)` (`main.tex` §1, L189–195). -/
def IsGeometricSpanner {X : Type*} [PseudoMetricSpace X] (G : SimpleGraph X) (t : ℝ) : Prop :=
  ∀ u v : X, ∃ p : G.Walk u v, p.IsPath ∧ walkWeight dist p ≤ t * dist u v

/-- An `h`-hop geometric `t`-spanner of `(X, dist)` (`main.tex` §1, L219–220). -/
def IsHopGeometricSpanner {X : Type*} [PseudoMetricSpace X]
    (G : SimpleGraph X) (h : ℕ) (t : ℝ) : Prop :=
  ∀ u v : X, ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ h ∧ walkWeight dist p ≤ t * dist u v

/-- A non-metric Steiner `h`-hop `t`-spanner of `(X, dist)` with vertex set `V`, terminal embedding
`ι : X ↪ V`, graph `G : SimpleGraph V`, and nonnegative symmetric edge weights `w`
(`main.tex` §1.1, L253 & §1.2, L325–327). -/
def IsSteinerHopSpanner {X V : Type*} [PseudoMetricSpace X]
    (ι : X ↪ V) (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (t : ℝ) : Prop :=
  (∀ u v : V, 0 ≤ w u v) ∧
  (∀ u v : V, w u v = w v u) ∧
  (∀ x y : X, ∀ p : G.Walk (ι x) (ι y), dist x y ≤ walkWeight w p) ∧
  (∀ x y : X, ∃ p : G.Walk (ι x) (ι y), p.IsPath ∧ p.length ≤ h ∧ walkWeight w p ≤ t * dist x y)

/-- Walk characterization of `IsGeometricSpanner`. -/
theorem isGeometricSpanner_iff_walk {X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph X} {t : ℝ} :
    IsGeometricSpanner G t ↔ ∀ u v : X, ∃ p : G.Walk u v, walkWeight dist p ≤ t * dist u v := by
  constructor
  · intro h u v
    obtain ⟨p, -, hw⟩ := h u v
    exact ⟨p, hw⟩
  · intro h u v
    obtain ⟨p, hw⟩ := h u v
    obtain ⟨q, hq, -, hqw⟩ := exists_isPath_le_of_walk (w := dist) (fun _ _ ↦ dist_nonneg) p
    exact ⟨q, hq, hqw.trans hw⟩

/-- Walk characterization of `IsHopGeometricSpanner`. -/
theorem isHopGeometricSpanner_iff_walk {X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph X} {h : ℕ} {t : ℝ} :
    IsHopGeometricSpanner G h t ↔
      ∀ u v : X, ∃ p : G.Walk u v, p.length ≤ h ∧ walkWeight dist p ≤ t * dist u v := by
  constructor
  · intro hsp u v
    obtain ⟨p, -, hlen, hw⟩ := hsp u v
    exact ⟨p, hlen, hw⟩
  · intro hsp u v
    obtain ⟨p, hlen, hw⟩ := hsp u v
    obtain ⟨q, hq, hql, hqw⟩ := exists_isPath_le_of_walk (w := dist) (fun _ _ ↦ dist_nonneg) p
    exact ⟨q, hq, hql.trans hlen, hqw.trans hw⟩

/-- Every `h`-hop `t`-spanner is a geometric `t`-spanner. -/
lemma IsHopGeometricSpanner.isGeometricSpanner {X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph X} {h : ℕ} {t : ℝ} (hsp : IsHopGeometricSpanner G h t) :
    IsGeometricSpanner G t := fun u v ↦ by
  obtain ⟨p, hp, -, hw⟩ := hsp u v
  exact ⟨p, hp, hw⟩

/-- Monotonicity of `IsHopGeometricSpanner` in the hop bound and stretch. -/
lemma IsHopGeometricSpanner.mono {X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph X} {h₁ h₂ : ℕ} {t₁ t₂ : ℝ}
    (hsp : IsHopGeometricSpanner G h₁ t₁) (hh : h₁ ≤ h₂) (ht : t₁ ≤ t₂) :
    IsHopGeometricSpanner G h₂ t₂ := fun u v ↦ by
  obtain ⟨p, hp, hlen, hw⟩ := hsp u v
  exact ⟨p, hp, hlen.trans hh, hw.trans (mul_le_mul_of_nonneg_right ht dist_nonneg)⟩

/-- Monotonicity of `IsGeometricSpanner` in the graph and stretch. -/
lemma IsGeometricSpanner.mono {X : Type*} [PseudoMetricSpace X]
    {G₁ G₂ : SimpleGraph X} {t₁ t₂ : ℝ}
    (hsp : IsGeometricSpanner G₁ t₁) (hG : G₁ ≤ G₂) (ht : t₁ ≤ t₂) :
    IsGeometricSpanner G₂ t₂ := by
  rw [isGeometricSpanner_iff_walk]
  intro u v
  obtain ⟨p, -, hw⟩ := hsp u v
  exact ⟨p.mapLe hG, by
    rw [walkWeight_mapLe]
    exact hw.trans (mul_le_mul_of_nonneg_right ht dist_nonneg)⟩

/-- Any geometric `h`-hop `t`-spanner is a Steiner `h`-hop `t`-spanner with `ι = refl`. -/
lemma IsHopGeometricSpanner.toSteiner {X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph X} {h : ℕ} {t : ℝ} (hsp : IsHopGeometricSpanner G h t) :
    IsSteinerHopSpanner (Function.Embedding.refl X) G dist h t :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_comm _ _, fun _ _ p ↦ dist_le_walkWeight_dist p, hsp⟩

/-- Characterization of `IsSteinerHopSpanner`. -/
lemma isSteinerHopSpanner_iff {X V : Type*} [PseudoMetricSpace X]
    {ι : X ↪ V} {G : SimpleGraph V} {w : V → V → ℝ} {h : ℕ} {t : ℝ} :
    IsSteinerHopSpanner ι G w h t ↔
      (∀ u v : V, 0 ≤ w u v) ∧
      (∀ u v : V, w u v = w v u) ∧
      (∀ x y : X, ∀ p : G.Walk (ι x) (ι y), dist x y ≤ walkWeight w p) ∧
      (∀ x y : X, ∃ p : G.Walk (ι x) (ι y),
        p.IsPath ∧ p.length ≤ h ∧ walkWeight w p ≤ t * dist x y) := Iff.rfl

/-- Nonnegativity of edge weights in a Steiner spanner. -/
lemma IsSteinerHopSpanner.weight_nonneg {X V : Type*} [PseudoMetricSpace X]
    {ι : X ↪ V} {G : SimpleGraph V} {w : V → V → ℝ} {h : ℕ} {t : ℝ}
    (hsp : IsSteinerHopSpanner ι G w h t) (u v : V) : 0 ≤ w u v := hsp.1 u v

/-- Symmetry of edge weights in a Steiner spanner. -/
lemma IsSteinerHopSpanner.weight_symm {X V : Type*} [PseudoMetricSpace X]
    {ι : X ↪ V} {G : SimpleGraph V} {w : V → V → ℝ} {h : ℕ} {t : ℝ}
    (hsp : IsSteinerHopSpanner ι G w h t) (u v : V) : w u v = w v u := hsp.2.1 u v

/-- Non-contracting distance lower bound for a Steiner spanner. -/
lemma IsSteinerHopSpanner.dist_le {X V : Type*} [PseudoMetricSpace X]
    {ι : X ↪ V} {G : SimpleGraph V} {w : V → V → ℝ} {h : ℕ} {t : ℝ}
    (hsp : IsSteinerHopSpanner ι G w h t) (x y : X) (p : G.Walk (ι x) (ι y)) :
    dist x y ≤ walkWeight w p := hsp.2.2.1 x y p

/-- Bounded-hop bounded-stretch path existence in a Steiner spanner. -/
lemma IsSteinerHopSpanner.exists_path {X V : Type*} [PseudoMetricSpace X]
    {ι : X ↪ V} {G : SimpleGraph V} {w : V → V → ℝ} {h : ℕ} {t : ℝ}
    (hsp : IsSteinerHopSpanner ι G w h t) (x y : X) :
    ∃ p : G.Walk (ι x) (ι y), p.IsPath ∧ p.length ≤ h ∧ walkWeight w p ≤ t * dist x y :=
  hsp.2.2.2 x y

/-- All terminals of a Steiner spanner are mutually reachable in `G`. -/
lemma IsSteinerHopSpanner.reachable_terminals {X V : Type*} [PseudoMetricSpace X]
    {ι : X ↪ V} {G : SimpleGraph V} {w : V → V → ℝ} {h : ℕ} {t : ℝ}
    (hsp : IsSteinerHopSpanner ι G w h t) (x y : X) :
    G.Reachable (ι x) (ι y) := by
  obtain ⟨p, -, -, -⟩ := hsp.exists_path x y
  exact ⟨p⟩

/-- Any finite graph in which a subset `S` of vertices lies in a single connected component has at
least `|S| - 1` edges. -/
theorem card_sub_one_le_card_edgeFinset_of_reachable {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {S : Finset V}
    (hreach : ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v) :
    S.card - 1 ≤ G.edgeFinset.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices hcomp : ∀ (H : SimpleGraph V) [Fintype H.edgeSet],
      Fintype.card V ≤ H.edgeFinset.card + Nat.card H.ConnectedComponent by
    by_cases hS : S.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hS
      let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
      have hS_sub : ∀ u ∈ S, G.connectedComponentMk u = c₀ := fun u hu ↦
        SimpleGraph.ConnectedComponent.sound (hreach u hu v₀ hv₀)
      have hcard_comp : Nat.card G.ConnectedComponent + (S.card - 1) ≤ Fintype.card V := by
        let T : Finset V := Finset.univ \ (S.erase v₀)
        have hsurj : Function.Surjective
            (fun x : T ↦ G.connectedComponentMk x.val) := by
          intro c
          induction c using SimpleGraph.ConnectedComponent.ind with
          | _ u =>
            by_cases hu : u ∈ S.erase v₀
            · refine ⟨⟨v₀, ?_⟩, ?_⟩
              · simp [T]
              · exact (hS_sub u (Finset.mem_of_mem_erase hu)).symm
            · exact ⟨⟨u, by simp [T, hu]⟩, rfl⟩
        have hle : Nat.card G.ConnectedComponent ≤ Fintype.card T := by
          have := Fintype.card_le_of_surjective _ hsurj
          simpa [Nat.card_eq_fintype_card] using this
        have hTcard : Fintype.card T = Fintype.card V - (S.card - 1) := by
          rw [Fintype.card_coe, Finset.card_sdiff]
          simp only [Finset.inter_univ, Finset.card_erase_of_mem hv₀, Finset.card_univ]
        have hS_le : S.card - 1 ≤ Fintype.card V :=
          (Nat.sub_le _ _).trans (Finset.card_le_univ S)
        omega
      have hG := hcomp G
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  intro H _
  generalize hm : H.edgeFinset.card = m
  induction m generalizing H with
  | zero =>
    have hHbot : H = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
    subst hHbot
    have hbij :
        Function.Bijective (SimpleGraph.connectedComponentMk (G := (⊥ : SimpleGraph V))) := by
      refine ⟨fun u v h ↦ ?_, fun c ↦ c.ind (fun u ↦ ⟨u, rfl⟩)⟩
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
      cases p with
      | nil => rfl
      | cons hadj _ => exact hadj.elim
    have hcard : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
    omega
  | succ k ih =>
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    let H' : SimpleGraph V := H.deleteEdges {e}
    have hH'card : H'.edgeFinset.card = k := by
      have hsub : H'.edgeFinset = H.edgeFinset.erase e := by
        ext x
        simp [H', SimpleGraph.edgeSet_deleteEdges, and_comm]
      rw [hsub, Finset.card_erase_of_mem he, hm]
      omega
    have hih := ih H' hH'card
    rcases e with ⟨a, b⟩
    have hcomp_le : Nat.card H'.ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1 := by
      let f : H'.ConnectedComponent → Option H.ConnectedComponent := fun c ↦
        if c = H'.connectedComponentMk b then none
        else some (SimpleGraph.ConnectedComponent.map
          (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)) c)
      have hinj : Function.Injective f := by
        intro c₁ c₂ heq
        dsimp only [f] at heq
        split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · have hmap := Option.some.inj heq
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ u =>
            induction c₂ using SimpleGraph.ConnectedComponent.ind with
            | _ v =>
              have hrH : H.Reachable u v := SimpleGraph.ConnectedComponent.exact hmap
              obtain ⟨p⟩ := hrH
              by_cases hp : s(a, b) ∈ p.edges
              · have hreach_ab : ∀ {x y : V} (q : H.Walk x y),
                    H'.Reachable x y ∨
                      (H'.Reachable x a ∨ H'.Reachable x b) ∧
                      (H'.Reachable y a ∨ H'.Reachable y b) := by
                  intro x y q
                  induction q with
                  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
                  | @cons x z y hxz q ihq =>
                    by_cases heq_e : s(x, z) = s(a, b)
                    · rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · rcases ihq with hzy | ⟨_, hy⟩
                        · exact Or.inr ⟨Or.inl (.refl _), Or.inr hzy.symm⟩
                        · exact Or.inr ⟨Or.inl (.refl _), hy⟩
                      · rcases ihq with hzy | ⟨_, hy⟩
                        · exact Or.inr ⟨Or.inr (.refl _), Or.inl hzy.symm⟩
                        · exact Or.inr ⟨Or.inr (.refl _), hy⟩
                    · have hxz' : H'.Adj x z :=
                        (SimpleGraph.deleteEdges_adj ..).mpr
                          ⟨hxz, Set.notMem_singleton_iff.mpr heq_e⟩
                      have hrxz : H'.Reachable x z := hxz'.reachable
                      rcases ihq with hzy | ⟨hz, hy⟩
                      · exact Or.inl (hrxz.trans hzy)
                      · exact Or.inr ⟨hz.imp hrxz.trans hrxz.trans, hy⟩
                rcases hreach_ab p with huv' | ⟨hu, hv⟩
                · exact SimpleGraph.ConnectedComponent.sound huv'
                · have hne_ub : ¬ H'.Reachable u b := fun h ↦
                    h1 (SimpleGraph.ConnectedComponent.sound h)
                  have hne_vb : ¬ H'.Reachable v b := fun h ↦
                    h2 (SimpleGraph.ConnectedComponent.sound h)
                  have hua : H'.Reachable u a := hu.resolve_right hne_ub
                  have hva : H'.Reachable v a := hv.resolve_right hne_vb
                  exact SimpleGraph.ConnectedComponent.sound (hua.trans hva.symm)
              · have hp' : H'.Reachable u v := by
                  refine ⟨p.transfer H' fun e' he' ↦ ?_⟩
                  have hne' : e' ≠ s(a, b) := fun h ↦ hp (h ▸ he')
                  change e' ∈ H'.edgeSet
                  rw [SimpleGraph.edgeSet_deleteEdges]
                  exact ⟨p.edges_subset_edgeSet he', Set.notMem_singleton_iff.mpr hne'⟩
                exact SimpleGraph.ConnectedComponent.sound hp'
      have hle := Fintype.card_le_of_injective f hinj
      simpa [Nat.card_eq_fintype_card] using hle
    omega

/-- Connectivity lower bound for Steiner spanners: any Steiner spanner of a finite metric space
`X` has at least `|X| - 1` edges. -/
theorem IsSteinerHopSpanner.card_sub_one_le_edges {X V : Type*} [PseudoMetricSpace X]
    [Fintype X] [Finite V] {ι : X ↪ V} {G : SimpleGraph V} [Fintype G.edgeSet]
    {w : V → V → ℝ} {h : ℕ} {t : ℝ} (hsp : IsSteinerHopSpanner ι G w h t) :
    Fintype.card X - 1 ≤ G.edgeFinset.card := by
  classical
  have hcard : (Finset.univ.image ι).card = Fintype.card X := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
  rw [← hcard]
  refine card_sub_one_le_card_edgeFinset_of_reachable G fun u hu v hv ↦ ?_
  rcases Finset.mem_image.mp hu with ⟨x, -, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, -, rfl⟩
  exact hsp.reachable_terminals x y

/-- **Question 1.1** (`main.tex:228-230`): Does every `n`-point
subset of high-dimensional Euclidean space admit an `O(1)`-spanner with `n^{1 + o(1)}` edges? -/
def SparseEuclideanSpannerQuestion : Prop :=
  ∃ t ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (d : ℕ)
    (X : Finset (EuclideanSpace ℝ (Fin d))),
    ∃ G : SimpleGraph X, IsGeometricSpanner G t ∧
      (G.edgeSet.ncard : ℝ) ≤ C * (X.card : ℝ) ^ (1 + ε)

end Spanners

/-! ### 3. Metric Nets and Aspect Ratio -/

section NetsAndAspectRatio

/-- An `r`-net of a metric space `(X, dist)` (`main.tex:334-339`): every point
of `X` lies within distance `r` of `N`, and distinct points of `N` are strictly more than `r`
apart. -/
def IsMetricNet {X : Type*} [PseudoMetricSpace X] (N : Set X) (r : ℝ) : Prop :=
  (∀ x : X, ∃ y ∈ N, dist x y ≤ r) ∧ N.Pairwise (fun u v ↦ r < dist u v)

/-- Relative `r`-net `N ⊆ S` inside a subset `S` of a metric space. -/
def IsMetricNetIn {X : Type*} [PseudoMetricSpace X] (S N : Set X) (r : ℝ) : Prop :=
  N ⊆ S ∧ (∀ x ∈ S, ∃ y ∈ N, dist x y ≤ r) ∧ N.Pairwise (fun u v ↦ r < dist u v)

/-- Characterization of `IsMetricNetIn`. -/
lemma isMetricNetIn_iff {X : Type*} [PseudoMetricSpace X] {S N : Set X} {r : ℝ} :
    IsMetricNetIn S N r ↔
      N ⊆ S ∧ (∀ x ∈ S, ∃ y ∈ N, dist x y ≤ r) ∧ N.Pairwise (fun u v ↦ r < dist u v) := Iff.rfl

/-- Characterization of `IsMetricNet`. -/
lemma isMetricNet_iff {X : Type*} [PseudoMetricSpace X] {N : Set X} {r : ℝ} :
    IsMetricNet N r ↔
      (∀ x : X, ∃ y ∈ N, dist x y ≤ r) ∧ N.Pairwise (fun u v ↦ r < dist u v) := Iff.rfl

/-- Every finite subset `S` of a metric space admits an `r`-net `N ⊆ S` for any `r ≥ 0`
(constructed as a maximal `r`-separated subset of `S`). -/
theorem exists_isMetricNetIn_finset {X : Type*} [MetricSpace X]
    (S : Finset X) {r : ℝ} (hr : 0 ≤ r) :
    ∃ N : Finset X, IsMetricNetIn (S : Set X) (N : Set X) r := by
  classical
  let sep : Finset (Finset X) :=
    S.powerset.filter fun A ↦ (A : Set X).Pairwise (fun u v ↦ r < dist u v)
  have hne : sep.Nonempty := ⟨∅, by simp [sep]⟩
  obtain ⟨N, hNmem, hNmax⟩ := sep.exists_max_image Finset.card hne
  have hNsub : N ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hNmem).1
  have hNsep : (N : Set X).Pairwise (fun u v ↦ r < dist u v) :=
    (Finset.mem_filter.mp hNmem).2
  refine ⟨N, hNsub, fun x hx ↦ ?_, hNsep⟩
  by_cases hxN : x ∈ N
  · exact ⟨x, hxN, by simp [hr]⟩
  · by_contra hfar
    push Not at hfar
    have hins_sep : ((insert x N : Finset X) : Set X).Pairwise (fun u v ↦ r < dist u v) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (huv rfl).elim
      · exact hfar v hv
      · rw [dist_comm]; exact hfar u hu
      · exact hNsep hu hv huv
    have hins_mem : insert x N ∈ sep :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hNsub), hins_sep⟩
    have hcard := hNmax (insert x N) hins_mem
    rw [Finset.card_insert_of_notMem hxN] at hcard
    omega

/-- Off-diagonal pairs of distinct points in a finite type `X`. -/
def offDiagPairs (X : Type*) [Fintype X] : Finset (X × X) :=
  Finset.univ.offDiag

lemma offDiagPairs_nonempty {X : Type*} [Fintype X]
    (hX : 2 ≤ Fintype.card X) : (offDiagPairs X).Nonempty := by
  have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := hnt
  exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩⟩

/-- Minimum distance between distinct points of a finite metric space with at least `2` points. -/
noncomputable def minPosDist {X : Type*} [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) : ℝ :=
  (offDiagPairs X).inf' (offDiagPairs_nonempty hX) (fun p ↦ dist p.1 p.2)

/-- Maximum distance between distinct points of a finite metric space with at least `2` points. -/
noncomputable def maxDist {X : Type*} [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) : ℝ :=
  (offDiagPairs X).sup' (offDiagPairs_nonempty hX) (fun p ↦ dist p.1 p.2)

/-- Aspect ratio `Φ = max_{u ≠ v} d(u, v) / min_{u ≠ v} d(u, v)` (`main.tex:479`). -/
noncomputable def aspectRatio {X : Type*} [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) : ℝ :=
  maxDist hX / minPosDist hX

lemma minPosDist_pos {X : Type*} [MetricSpace X] [Fintype X] (hX : 2 ≤ Fintype.card X) :
    0 < minPosDist hX := by
  classical
  unfold minPosDist
  rw [Finset.lt_inf'_iff]
  intro p hp
  exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2

lemma minPosDist_le_dist {X : Type*} [MetricSpace X] [Fintype X] (hX : 2 ≤ Fintype.card X)
    {u v : X} (huv : u ≠ v) :
    minPosDist hX ≤ dist u v := by
  classical
  unfold minPosDist
  exact Finset.inf'_le (f := fun p : X × X ↦ dist p.1 p.2) (b := (u, v))
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩)

lemma dist_le_maxDist {X : Type*} [MetricSpace X] [Fintype X] (hX : 2 ≤ Fintype.card X)
    (u v : X) :
    dist u v ≤ maxDist hX := by
  classical
  by_cases huv : u = v
  · subst huv
    rw [dist_self]
    obtain ⟨p, hp⟩ := offDiagPairs_nonempty hX
    exact dist_nonneg.trans (Finset.le_sup' (f := fun q : X × X ↦ dist q.1 q.2) hp)
  · unfold maxDist
    exact Finset.le_sup' (f := fun p : X × X ↦ dist p.1 p.2) (b := (u, v))
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩)

lemma one_le_aspectRatio {X : Type*} [MetricSpace X] [Fintype X] (hX : 2 ≤ Fintype.card X) :
    1 ≤ aspectRatio hX := by
  classical
  obtain ⟨p, hp⟩ := offDiagPairs_nonempty hX
  have hmin : minPosDist hX ≤ maxDist hX :=
    (minPosDist_le_dist hX (Finset.mem_offDiag.mp hp).2.2).trans (dist_le_maxDist hX p.1 p.2)
  exact (one_le_div (minPosDist_pos hX)).mpr hmin

lemma dist_le_aspectRatio_mul_minPosDist {X : Type*} [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) (u v : X) :
    dist u v ≤ aspectRatio hX * minPosDist hX := by
  rw [aspectRatio, div_mul_cancel₀ _ (minPosDist_pos hX).ne']
  exact dist_le_maxDist hX u v

lemma le_minPosDist {X : Type*} [MetricSpace X] [Fintype X] (hX : 2 ≤ Fintype.card X)
    {c : ℝ} (hc : ∀ u v : X, u ≠ v → c ≤ dist u v) :
    c ≤ minPosDist hX := by
  classical
  unfold minPosDist
  rw [Finset.le_inf'_iff]
  intro p hp
  exact hc p.1 p.2 (Finset.mem_offDiag.mp hp).2.2

lemma maxDist_le {X : Type*} [MetricSpace X] [Fintype X] (hX : 2 ≤ Fintype.card X)
    {C : ℝ} (hC : ∀ u v : X, u ≠ v → dist u v ≤ C) :
    maxDist hX ≤ C := by
  classical
  unfold maxDist
  rw [Finset.sup'_le_iff]
  intro p hp
  exact hC p.1 p.2 (Finset.mem_offDiag.mp hp).2.2

lemma aspectRatio_le {X : Type*} [MetricSpace X] [Fintype X] (hX : 2 ≤ Fintype.card X)
    {c C : ℝ} (hc_pos : 0 < c)
    (hc : ∀ u v : X, u ≠ v → c ≤ dist u v) (hC : ∀ u v : X, u ≠ v → dist u v ≤ C) :
    aspectRatio hX ≤ C / c := by
  classical
  obtain ⟨p, hp⟩ := offDiagPairs_nonempty hX
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hCnn : 0 ≤ C := by linarith [hc_pos, hc p.1 p.2 hne, hC p.1 p.2 hne]
  rw [aspectRatio]
  exact div_le_div₀ hCnn (maxDist_le hX hC) hc_pos (le_minPosDist hX hc)

end NetsAndAspectRatio

/-! ### 4. The Hamming Cube `{0, 1}^d` in `ℓ_p^d` -/

section HammingCube

/-- Canonical embedding of the `d`-dimensional Hamming cube `{0, 1}^d` (`Fin d → Bool`) into
`ℓ_p^d = PiLp p (fun _ : Fin d ↦ ℝ)`. -/
def hypercubeEmbed (p : ℝ≥0∞) (d : ℕ) : (Fin d → Bool) ↪ PiLp p (fun _ : Fin d ↦ ℝ) where
  toFun x := WithLp.toLp p fun i ↦ if x i then (1 : ℝ) else 0
  inj' x y h := by
    funext i
    have hi : (if x i then (1 : ℝ) else 0) = (if y i then (1 : ℝ) else 0) :=
      congrFun (congrArg WithLp.ofLp h) i
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- Coordinate evaluation of `hypercubeEmbed`. -/
@[simp]
lemma hypercubeEmbed_apply (p : ℝ≥0∞) (d : ℕ) (x : Fin d → Bool) (i : Fin d) :
    hypercubeEmbed p d x i = if x i then (1 : ℝ) else 0 := by
  dsimp [hypercubeEmbed]; rfl

/-- The finite pointset `{0, 1}^d ⊂ ℓ_p^d`. -/
noncomputable def hammingCubeSet (p : ℝ≥0∞) (d : ℕ) : Finset (PiLp p (fun _ : Fin d ↦ ℝ)) := by
  classical
  exact Finset.univ.image (hypercubeEmbed p d)

lemma card_hammingCubeSet (p : ℝ≥0∞) (d : ℕ) : (hammingCubeSet p d).card = 2 ^ d := by
  classical
  unfold hammingCubeSet
  rw [Finset.card_image_of_injective _ (hypercubeEmbed p d).injective,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Bijection between `Fin d → Bool` and the embedded Hamming cube `hammingCubeSet p d`. -/
noncomputable def hammingCubeEquiv (p : ℝ≥0∞) (d : ℕ) :
    (Fin d → Bool) ≃ hammingCubeSet p d := by
  classical
  exact Equiv.ofBijective
    (fun x ↦ ⟨hypercubeEmbed p d x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun _ _ h ↦ (hypercubeEmbed p d).injective (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by
       rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩
       exact ⟨x, rfl⟩⟩

lemma hammingCubeEquiv_coe (p : ℝ≥0∞) (d : ℕ) (x : Fin d → Bool) :
    (hammingCubeEquiv p d x : PiLp p (fun _ : Fin d ↦ ℝ)) = hypercubeEmbed p d x := by
  dsimp [hammingCubeEquiv]; rfl

/-- Coordinatewise `ℓ_p` distance formula on `{0, 1}^d`: for `1 ≤ p < ∞`,
`‖u - v‖_p^p = hammingDist u v` (`main.tex` Remark 3.2). -/
theorem dist_hypercubeEmbed_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (d : ℕ)
    (u v : Fin d → Bool) :
    dist (hypercubeEmbed p d u) (hypercubeEmbed p d v) ^ p.toReal = (hammingDist u v : ℝ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp_pos : 0 < p.toReal := by
    have h1 : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp hp1
    linarith
  rw [PiLp.dist_eq_sum hp_pos]
  have hsum : ∑ i : Fin d, dist (hypercubeEmbed p d u i) (hypercubeEmbed p d v i) ^ p.toReal =
      (hammingDist u v : ℝ) := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hypercubeEmbed_apply]
    cases hu : u i <;> cases hv : v i <;> simp [Real.zero_rpow hp_pos.ne']
  rw [hsum, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Exact `ℓ_1` distance on `{0, 1}^d`: `‖u - v‖_1 = hammingDist u v`. -/
theorem dist_hypercubeEmbed_one (d : ℕ) (u v : Fin d → Bool) :
    dist (hypercubeEmbed 1 d u) (hypercubeEmbed 1 d v) = (hammingDist u v : ℝ) := by
  have h := dist_hypercubeEmbed_rpow (p := 1) ENNReal.one_ne_top d u v
  simpa using h

/-- Remark 3.2 identity (`main.tex:460`): `‖u - v‖_1 = ‖u - v‖_p^p` for all `u, v ∈ {0, 1}^d`. -/
theorem dist_hypercubeEmbed_one_eq_lp_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (d : ℕ)
    (u v : Fin d → Bool) :
    dist (hypercubeEmbed 1 d u) (hypercubeEmbed 1 d v) =
      dist (hypercubeEmbed p d u) (hypercubeEmbed p d v) ^ p.toReal := by
  rw [dist_hypercubeEmbed_one, dist_hypercubeEmbed_rpow hp]

/-- Distance on `hammingCubeSet 1 d` agrees with `hammingDist` under `hammingCubeEquiv 1 d`. -/
theorem dist_hammingCubeEquiv_one (d : ℕ) (u v : Fin d → Bool) :
    dist (hammingCubeEquiv 1 d u) (hammingCubeEquiv 1 d v) = (hammingDist u v : ℝ) :=
  dist_hypercubeEmbed_one d u v

/-- Distance on `hammingCubeSet p d` raised to power `p.toReal` equals `hammingDist`. -/
theorem dist_hammingCubeEquiv_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (d : ℕ)
    (u v : Fin d → Bool) :
    dist (hammingCubeEquiv p d u) (hammingCubeEquiv p d v) ^ p.toReal = (hammingDist u v : ℝ) :=
  dist_hypercubeEmbed_rpow hp d u v

end HammingCube

/-! ### 5. Locality-Sensitive Hashing and Capped Decompositions -/

section LSHAndCapped

/-- An `(r, R, p, q)`-sensitive hash family on a metric space `X` (`main.tex:345-359`): a
probability space `(Ω, μ)` and hash map `H : Ω → X → U` with measurable
collision events `{ω | H ω x = H ω y}` such that close points (`dist x y ≤ r`) collide with
probability at least `p` and far points (`R < dist x y`) collide with probability at most `q`. -/
def IsLSHFamily {X U Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → X → U) (r R p q : ℝ) : Prop :=
  (∀ x y : X, MeasurableSet {ω | H ω x = H ω y}) ∧
  (∀ x y : X, dist x y ≤ r → p ≤ μ.real {ω | H ω x = H ω y}) ∧
  (∀ x y : X, R < dist x y → μ.real {ω | H ω x = H ω y} ≤ q)

/-- Two points `x, y` lie in the same cluster of a `Finpartition` of `Finset.univ`. -/
def SamePart {X : Type*} [DecidableEq X] [Fintype X]
    (P : Finpartition (Finset.univ : Finset X)) (x y : X) : Prop :=
  ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C

/-- Every cluster of `P` has diameter at most `Δ`. -/
def IsBoundedDiamPartition {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    (P : Finpartition (Finset.univ : Finset X)) (Δ : ℝ) : Prop :=
  ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Δ

/-- Probability that `x` and `y` fall in the same cluster under a distribution `D` over
partitions of a finite metric space `X`. -/
noncomputable def samePartProb {X : Type*} [DecidableEq X] [Fintype X]
    (D : PMF (Finpartition (Finset.univ : Finset X))) (x y : X) : ℝ :=
  (D.toOuterMeasure {P | SamePart P x y}).toReal

/-- A `(τ, Δ, η)`-capped probabilistic decomposition of a finite metric space `X`
(`main.tex:556-562`, Definition 4.4). -/
def IsCappedDecomp {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    (D : PMF (Finpartition (Finset.univ : Finset X))) (τ Δ η : ℝ) : Prop :=
  (∀ P ∈ D.support, IsBoundedDiamPartition P Δ) ∧
  (∀ x y : X, dist x y ≤ Δ / τ → η ≤ samePartProb D x y)

/-- A finite metric space `X` admits a `(τ, η)`-capped decomposition if it admits a
`(τ, Δ, η)`-capped decomposition for every `Δ > 0` (`main.tex:561`). -/
def AdmitsCappedDecomp {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    (τ η : ℝ) : Prop :=
  ∀ Δ : ℝ, 0 < Δ → ∃ D : PMF (Finpartition (Finset.univ : Finset X)), IsCappedDecomp D τ Δ η

lemma samePart_refl {X : Type*} [DecidableEq X] [Fintype X]
    (P : Finpartition (Finset.univ : Finset X)) (x : X) : SamePart P x x := by
  have hx : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ x
  rw [Finset.mem_sup] at hx
  obtain ⟨C, hC, hxC⟩ := hx
  exact ⟨C, hC, hxC, hxC⟩

lemma samePart_symm {X : Type*} [DecidableEq X] [Fintype X]
    {P : Finpartition (Finset.univ : Finset X)} {x y : X} (h : SamePart P x y) :
    SamePart P y x := by
  obtain ⟨C, hC, hx, hy⟩ := h
  exact ⟨C, hC, hy, hx⟩

lemma samePart_trans {X : Type*} [DecidableEq X] [Fintype X]
    {P : Finpartition (Finset.univ : Finset X)} {x y z : X}
    (hxy : SamePart P x y) (hyz : SamePart P y z) : SamePart P x z := by
  obtain ⟨C₁, hC₁, hx₁, hy₁⟩ := hxy
  obtain ⟨C₂, hC₂, hy₂, hz₂⟩ := hyz
  have hEq : C₁ = C₂ := by
    by_contra hne
    have hdisj := P.disjoint hC₁ hC₂ hne
    exact Finset.disjoint_left.mp hdisj hy₁ hy₂
  subst hEq
  exact ⟨C₁, hC₁, hx₁, hz₂⟩

/-- Every `Finpartition` of `Finset.univ` is finite in number when `X` is finite. -/
theorem finite_finpartition_univ (X : Type*) [DecidableEq X] [Fintype X] :
    Finite (Finpartition (Finset.univ : Finset X)) := by
  refine Finite.of_injective (fun P : Finpartition (Finset.univ : Finset X) ↦ P.parts) ?_
  intro P Q h
  exact Finpartition.ext h

/-- The sum of `(D a).toReal` over a finite type equals `1`. -/
theorem sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  have h := D.tsum_coe
  rw [tsum_fintype] at h
  have hfin : ∀ a ∈ (Finset.univ : Finset α), D a ≠ ⊤ := fun a _ ↦ D.apply_ne_top a
  rw [← ENNReal.toReal_sum hfin, h, ENNReal.toReal_one]

/-- Characterization of `IsLSHFamily`. -/
lemma isLSHFamily_iff {X U Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → X → U} {r R p q : ℝ} :
    IsLSHFamily μ H r R p q ↔
      (∀ x y : X, MeasurableSet {ω | H ω x = H ω y}) ∧
      (∀ x y : X, dist x y ≤ r → p ≤ μ.real {ω | H ω x = H ω y}) ∧
      (∀ x y : X, R < dist x y → μ.real {ω | H ω x = H ω y} ≤ q) := Iff.rfl

/-- Measurability of collision events in an LSH family. -/
lemma IsLSHFamily.measurableSet_eq {X U Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → X → U} {r R p q : ℝ} (h : IsLSHFamily μ H r R p q) (x y : X) :
    MeasurableSet {ω | H ω x = H ω y} := h.1 x y

/-- Close-pair collision lower bound in an LSH family. -/
lemma IsLSHFamily.close_le {X U Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → X → U} {r R p q : ℝ} (h : IsLSHFamily μ H r R p q)
    {x y : X} (hxy : dist x y ≤ r) : p ≤ μ.real {ω | H ω x = H ω y} := h.2.1 x y hxy

/-- Far-pair collision upper bound in an LSH family. -/
lemma IsLSHFamily.far_le {X U Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → X → U} {r R p q : ℝ} (h : IsLSHFamily μ H r R p q)
    {x y : X} (hxy : R < dist x y) : μ.real {ω | H ω x = H ω y} ≤ q := h.2.2 x y hxy

/-- Characterization of `IsBoundedDiamPartition`. -/
lemma isBoundedDiamPartition_iff {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    {P : Finpartition (Finset.univ : Finset X)} {Δ : ℝ} :
    IsBoundedDiamPartition P Δ ↔ ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Δ := Iff.rfl

/-- Characterization of `IsCappedDecomp`. -/
lemma isCappedDecomp_iff {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    {D : PMF (Finpartition (Finset.univ : Finset X))} {τ Δ η : ℝ} :
    IsCappedDecomp D τ Δ η ↔
      (∀ P ∈ D.support, IsBoundedDiamPartition P Δ) ∧
      (∀ x y : X, dist x y ≤ Δ / τ → η ≤ samePartProb D x y) := Iff.rfl

/-- Support diameter bound of a capped decomposition. -/
lemma IsCappedDecomp.diam_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    {D : PMF (Finpartition (Finset.univ : Finset X))} {τ Δ η : ℝ}
    (h : IsCappedDecomp D τ Δ η) {P} (hP : P ∈ D.support) : IsBoundedDiamPartition P Δ :=
  h.1 P hP

/-- Close-pair co-clustering probability lower bound of a capped decomposition. -/
lemma IsCappedDecomp.prob_ge {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    {D : PMF (Finpartition (Finset.univ : Finset X))} {τ Δ η : ℝ}
    (h : IsCappedDecomp D τ Δ η) {x y : X} (hxy : dist x y ≤ Δ / τ) : η ≤ samePartProb D x y :=
  h.2 x y hxy

/-- Characterization of `AdmitsCappedDecomp`. -/
lemma admitsCappedDecomp_iff {X : Type*} [PseudoMetricSpace X] [DecidableEq X] [Fintype X]
    {τ η : ℝ} :
    AdmitsCappedDecomp (X := X) τ η ↔
      ∀ Δ : ℝ, 0 < Δ → ∃ D : PMF (Finpartition (Finset.univ : Finset X)),
        IsCappedDecomp D τ Δ η := Iff.rfl

/-- Characterization of `SamePart`. -/
lemma samePart_iff {X : Type*} [DecidableEq X] [Fintype X]
    {P : Finpartition (Finset.univ : Finset X)} {x y : X} :
    SamePart P x y ↔ ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C := Iff.rfl

/-- Computable decidability of `SamePart`. -/
instance instDecidableSamePart {X : Type*} [DecidableEq X] [Fintype X]
    (P : Finpartition (Finset.univ : Finset X)) (x y : X) : Decidable (SamePart P x y) :=
  decidable_of_iff (∃ C ∈ P.parts, x ∈ C ∧ y ∈ C) samePart_iff.symm

/-- `samePartProb` expressed directly via `PMF.toOuterMeasure`. -/
theorem samePartProb_eq_toOuterMeasure {X : Type*} [DecidableEq X] [Fintype X]
    (D : PMF (Finpartition (Finset.univ : Finset X))) (x y : X) :
    samePartProb D x y = (D.toOuterMeasure {P | SamePart P x y}).toReal := by
  rw [samePartProb]

/-- `samePartProb` expressed as a finite sum given a `Fintype` instance on `Finpartition`. -/
theorem samePartProb_eq_sum {X : Type*} [DecidableEq X] [Fintype X]
    [Fintype (Finpartition (Finset.univ : Finset X))]
    (D : PMF (Finpartition (Finset.univ : Finset X))) (x y : X) :
    samePartProb D x y =
      ∑ P : Finpartition (Finset.univ : Finset X),
        if SamePart P x y then (D P).toReal else 0 := by
  rw [samePartProb, PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases h : SamePart P x y <;> simp [Set.indicator, h]
  · intro P _
    by_cases h : SamePart P x y <;> simp [Set.indicator, h, PMF.apply_ne_top]

/-- Complement probability `1 - samePartProb D x y` as a finite sum. -/
theorem one_sub_samePartProb_eq_sum {X : Type*} [DecidableEq X] [Fintype X]
    [Fintype (Finpartition (Finset.univ : Finset X))]
    (D : PMF (Finpartition (Finset.univ : Finset X))) (x y : X) :
    1 - samePartProb D x y =
      ∑ P : Finpartition (Finset.univ : Finset X),
        if SamePart P x y then 0 else (D P).toReal := by
  rw [samePartProb_eq_sum]
  have h1 : (1 : ℝ) = ∑ P : Finpartition (Finset.univ : Finset X), (D P).toReal :=
    (sum_pmf_toReal_eq_one D).symm
  conv_lhs => rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases h : SamePart P x y <;> simp [h]

end LSHAndCapped

end Papers.arxiv_2608_08706
