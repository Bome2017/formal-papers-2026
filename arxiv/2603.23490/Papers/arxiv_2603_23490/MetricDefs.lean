module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Preliminaries, Doubling Dimension, Packing Bound, and Weighted Graph Distances

This module establishes the foundational metric-space and geometric-graph definitions for
Sujoy Bhore, Jonathan Conroy, and Arnold Filtser, *Dynamic Light Spanners in Doubling Metrics*
(`arXiv:2603.23490`), Section 1 and Section 2.1:

* Doubling dimension `HasDoublingDim` (Section 1), including subspace stability and stability
  under bounded-stretch spanner metrics (`[FS20, Observation 7]`).
* `(a, b)`-bounded point sets `IsBoundedPointSet` (Section 1.1).
* Geometric edge weight `distWeight` on `Sym2 X`, extended-nonnegative shortest-path distance
  `graphDist` in `ℝ≥0∞` (safely returning `⊤` for unreachable pairs and bridging to
  `SimpleGraph.vertexDist` on reachable pairs), `IsMetricSpanner`, MST weight `mstWeight`
  (bridged to `CslibFrontier`'s `SimpleGraph.IsMST` and `SimpleGraph.edgeWeightSum`), and
  `HasLightness`.
* Observation 2.1 (`obs:packing`): the packing bound in doubling metrics (`packing_bound_pow` and
  `packing_bound`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

/-! ### Doubling Dimension and Packing Bound -/

section Doubling

/-- A metric space `(X, dist)` has doubling dimension `d : ℕ` if for every `x : X` and `r > 0`,
the closed ball `Metric.closedBall x r` can be covered by at most `2 ^ d` closed balls of radius
`r / 2` centered at points of `X` (Section 1 of `arXiv:2603.23490`). -/
def HasDoublingDim (X : Type*) [PseudoMetricSpace X] (d : ℕ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r →
    ∃ Y : Finset X, Y.card ≤ 2 ^ d ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ Y, Metric.closedBall y (r / 2)

variable {X : Type*} [PseudoMetricSpace X]

/-- Iterated halving cover in a metric space of doubling dimension `d`: any closed ball of radius
`r > 0` can be covered by at most `(2 ^ d) ^ k` closed balls of radius `r / 2 ^ k`. -/
theorem HasDoublingDim.exists_cover_div_two_pow {d : ℕ} (hd : HasDoublingDim X d)
    (x : X) {r : ℝ} (hr : 0 < r) :
    ∀ k : ℕ, ∃ Y : Finset X, Y.card ≤ (2 ^ d) ^ k ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ Y, Metric.closedBall y (r / (2 : ℝ) ^ k)
  | 0 => by
    refine ⟨{x}, by simp, ?_⟩
    intro z hz
    simpa using hz
  | k + 1 => by
    classical
    obtain ⟨Y, hYcard, hYcov⟩ := hd.exists_cover_div_two_pow x hr k
    have hrk : 0 < r / (2 : ℝ) ^ k := div_pos hr (by positivity)
    have hstep : ∀ y : X, ∃ Z : Finset X, Z.card ≤ 2 ^ d ∧
        Metric.closedBall y (r / (2 : ℝ) ^ k) ⊆
          ⋃ z ∈ Z, Metric.closedBall z ((r / (2 : ℝ) ^ k) / 2) :=
      fun y ↦ hd y (r / (2 : ℝ) ^ k) hrk
    choose f hfcard hfcov using hstep
    refine ⟨Y.biUnion f, ?_, ?_⟩
    · calc
        (Y.biUnion f).card ≤ ∑ y ∈ Y, (f y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Y, 2 ^ d := Finset.sum_le_sum fun y _ ↦ hfcard y
        _ = Y.card * 2 ^ d := by simp
        _ ≤ (2 ^ d) ^ k * 2 ^ d := Nat.mul_le_mul_right _ hYcard
        _ = (2 ^ d) ^ (k + 1) := by rw [pow_succ]
    · intro z hz
      have hzY := hYcov hz
      simp only [Set.mem_iUnion, exists_prop] at hzY ⊢
      obtain ⟨y, hyY, hzy⟩ := hzY
      have hzfy := hfcov y hzy
      simp only [Set.mem_iUnion, exists_prop] at hzfy
      obtain ⟨w, hwfy, hzw⟩ := hzfy
      refine ⟨w, Finset.mem_biUnion.mpr ⟨y, hyY, hwfy⟩, ?_⟩
      have hrad : (r / (2 : ℝ) ^ k) / 2 = r / (2 : ℝ) ^ (k + 1) := by
        rw [div_div, pow_succ]
      rwa [← hrad]

/-- A metric space with doubling dimension `0` is a `Subsingleton`. -/
theorem HasDoublingDim.subsingleton_of_zero {M : Type*} [MetricSpace M]
    (h0 : HasDoublingDim M 0) : Subsingleton M := by
  refine ⟨fun a b ↦ ?_⟩
  by_contra hne
  have hpos : 0 < dist a b := dist_pos.mpr hne
  obtain ⟨Y, hYcard, hYcov⟩ := h0.exists_cover_div_two_pow a hpos 2
  have hle1 : Y.card ≤ 1 := by simpa using hYcard
  have ha : a ∈ Metric.closedBall a (dist a b) := by
    simp [Metric.mem_closedBall, dist_self, hpos.le]
  have hb : b ∈ Metric.closedBall a (dist a b) := by
    rw [Metric.mem_closedBall, dist_comm]
  have haY := hYcov ha
  have hbY := hYcov hb
  simp only [Set.mem_iUnion, exists_prop] at haY hbY
  obtain ⟨y₁, hy₁, hay₁⟩ := haY
  obtain ⟨y₂, hy₂, hby₂⟩ := hbY
  have hy_eq : y₁ = y₂ := Finset.card_le_one.mp hle1 y₁ hy₁ y₂ hy₂
  subst hy_eq
  rw [Metric.mem_closedBall] at hay₁ hby₂
  have htri : dist a b ≤ dist a y₁ + dist b y₁ := by
    simpa [dist_comm] using dist_triangle a y₁ b
  have h24 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h24] at hay₁ hby₂
  linarith

/-- Any nontrivial metric space of doubling dimension `d` satisfies `1 ≤ d`. -/
theorem HasDoublingDim.one_le_of_nontrivial {M : Type*} [MetricSpace M] {d : ℕ}
    (hd : HasDoublingDim M d) [Nontrivial M] : 1 ≤ d := by
  by_contra h
  have hd0 : d = 0 := by omega
  subst hd0
  have := hd.subsingleton_of_zero
  exact false_of_nontrivial_of_subsingleton M

/-- The real line `ℝ` has doubling dimension `1` (concrete non-degenerate witness). -/
theorem hasDoublingDim_real : HasDoublingDim ℝ 1 := by
  intro x r hr
  classical
  refine ⟨{x - r / 2, x + r / 2}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
      Metric.mem_closedBall, Real.dist_eq, abs_le]
    by_cases hxy : y ≤ x
    · exact ⟨x - r / 2, Or.inl rfl, by constructor <;> linarith⟩
    · exact ⟨x + r / 2, Or.inr rfl, by constructor <;> linarith⟩

/-- **Observation 2.1 (`obs:packing`, Packing bound)**: Let `N` be a finite set of points pairwise
at distance at least `Δ > 0`. For any `α ≥ 1` and `x ∈ X`, the intersection `B(x, α · Δ) ∩ N`
has cardinality at most `(2 ^ d) ^ (Nat.clog 2 ⌈2 * α⌉₊ + 1)`. -/
theorem packing_bound_pow {d : ℕ} (hd : HasDoublingDim X d)
    (N : Finset X) {Δ α : ℝ} (hΔ : 0 < Δ) (hα : 1 ≤ α)
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → Δ ≤ dist u v) (x : X) :
    (N.filter fun y ↦ dist y x ≤ α * Δ).card ≤ (2 ^ d) ^ (Nat.clog 2 ⌈2 * α⌉₊ + 1) := by
  classical
  set k : ℕ := Nat.clog 2 ⌈2 * α⌉₊ + 1
  set S : Finset X := N.filter fun y ↦ dist y x ≤ α * Δ
  have hr : 0 < α * Δ := by positivity
  obtain ⟨Y, hYcard, hYcov⟩ := hd.exists_cover_div_two_pow x hr k
  have h2k_gt : 2 * α < (2 : ℝ) ^ k := by
    have hceil : 2 * α ≤ (⌈2 * α⌉₊ : ℝ) := Nat.le_ceil _
    have hclog : (⌈2 * α⌉₊ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈2 * α⌉₊) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈2 * α⌉₊
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 ⌈2 * α⌉₊) := by positivity
    have hmul : (2 : ℝ) ^ k = (2 : ℝ) ^ (Nat.clog 2 ⌈2 * α⌉₊) * 2 := by
      simp [k, pow_succ]
    linarith
  have hrad_lt : α * Δ / (2 : ℝ) ^ k < Δ / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have := mul_lt_mul_of_pos_right h2k_gt hΔ
    linarith
  have hex : ∀ z ∈ S, ∃ y ∈ Y, dist z y ≤ α * Δ / (2 : ℝ) ^ k := by
    intro z hz
    have hzball : z ∈ Metric.closedBall x (α * Δ) := (Finset.mem_filter.mp hz).2
    have hcov := hYcov hzball
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_closedBall] at hcov
    exact hcov
  choose f hfY hfdist using hex
  have hinj : Set.InjOn (fun z : S ↦ f z.1 z.2) Set.univ := by
    rintro ⟨u, hu⟩ _ ⟨v, hv⟩ _ hfeq
    dsimp only at hfeq
    by_contra hne
    have huv_ne : u ≠ v := fun h ↦ hne (Subtype.ext h)
    have hduv : Δ ≤ dist u v :=
      hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv_ne
    have htri : dist u v ≤ dist u (f u hu) + dist v (f u hu) := by
      simpa [dist_comm] using dist_triangle u (f u hu) v
    have hfu : dist u (f u hu) < Δ / 2 := (hfdist u hu).trans_lt hrad_lt
    have hfv : dist v (f u hu) < Δ / 2 := by
      rw [hfeq]
      exact (hfdist v hv).trans_lt hrad_lt
    linarith
  have hcard_le : S.card ≤ Y.card := by
    have h1 : S.attach.card ≤ Y.card := by
      refine Finset.card_le_card_of_injOn (fun z ↦ f z.1 z.2) ?_ ?_
      · intro z _; exact hfY z.1 z.2
      · intro a _ b _ h; exact hinj (Set.mem_univ a) (Set.mem_univ b) h
    simpa using h1
  exact hcard_le.trans hYcard

/-- Explicit polynomial form of **Observation 2.1 (`obs:packing`)**:
`|B(x, α · Δ) ∩ N| ≤ (8 * α) ^ d` for all `α ≥ 1` and `Δ > 0`. -/
theorem packing_bound {d : ℕ} (hd : HasDoublingDim X d)
    (N : Finset X) {Δ α : ℝ} (hΔ : 0 < Δ) (hα : 1 ≤ α)
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → Δ ≤ dist u v) (x : X) :
    ((N.filter fun y ↦ dist y x ≤ α * Δ).card : ℝ) ≤ (8 * α) ^ d := by
  have hpow := packing_bound_pow hd N hΔ hα hsep x
  have hcast : ((N.filter fun y ↦ dist y x ≤ α * Δ).card : ℝ) ≤
      ((2 : ℝ) ^ (Nat.clog 2 ⌈2 * α⌉₊ + 1)) ^ d := by
    have hnat : ((2 ^ d) ^ (Nat.clog 2 ⌈2 * α⌉₊ + 1) : ℝ) =
        ((2 : ℝ) ^ (Nat.clog 2 ⌈2 * α⌉₊ + 1)) ^ d := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [← hnat]
    exact_mod_cast hpow
  refine hcast.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  set m : ℕ := ⌈2 * α⌉₊
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ 2 * α := by linarith
    have h2 : (2 : ℝ) ≤ (m : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hclog_pos : 1 ≤ Nat.clog 2 m := by
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
      rw [h0, pow_zero] at hle
      omega)
  have hlt_m : 2 ^ (Nat.clog 2 m - 1) < m :=
    Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < m)
  have hle_pred : 2 ^ (Nat.clog 2 m - 1) ≤ m - 1 := Nat.le_sub_one_of_lt hlt_m
  have hle_2a : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) ≤ 2 * α := by
    have h1 : ((m - 1 : ℕ) : ℝ) < 2 * α := by
      have hm1 : (1 : ℕ) ≤ m := by omega
      rw [Nat.cast_sub hm1, Nat.cast_one]
      have hlt' : (m : ℝ) - 1 < 2 * α := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * α)
        linarith
      exact hlt'
    exact (Nat.cast_le.mpr hle_pred).trans h1.le
  have heq : Nat.clog 2 m + 1 = (Nat.clog 2 m - 1) + 2 := by omega
  rw [heq, pow_add]
  have hcast' : (2 : ℝ) ^ (Nat.clog 2 m - 1) ≤ 2 * α := by simpa using hle_2a
  norm_num
  linarith

/-- Hereditary doubling dimension on any subset `S : Set X`: if `X` has doubling dimension `d`,
then the subtype `S` has doubling dimension `2 * d`. -/
theorem HasDoublingDim.subtype {d : ℕ} (hd : HasDoublingDim X d) (S : Set X) :
    HasDoublingDim S (2 * d) := by
  classical
  intro ⟨x, hx⟩ r hr
  obtain ⟨Y, hYcard, hYcov⟩ := hd.exists_cover_div_two_pow x hr 2
  have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h22] at hYcov
  let Yne : Finset X := Y.filter fun y ↦ ∃ z : S, dist z.1 y ≤ r / 4
  have hpick : ∀ y ∈ Yne, ∃ z : S, dist z.1 y ≤ r / 4 := fun y hy ↦ (Finset.mem_filter.mp hy).2
  choose g hg using hpick
  let Z : Finset S := Yne.attach.image fun y ↦ g y.1 y.2
  refine ⟨Z, ?_, ?_⟩
  · calc
      Z.card ≤ Yne.attach.card := Finset.card_image_le
      _ = Yne.card := Finset.card_attach
      _ ≤ Y.card := Finset.card_filter_le _ _
      _ ≤ (2 ^ d) ^ 2 := hYcard
      _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  · intro ⟨w, hw⟩ hwb
    have hwb' : w ∈ Metric.closedBall x r := hwb
    have hwY := hYcov hwb'
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_closedBall] at hwY ⊢
    obtain ⟨y, hyY, hwy⟩ := hwY
    have hyne : y ∈ Yne := Finset.mem_filter.mpr ⟨hyY, ⟨⟨w, hw⟩, hwy⟩⟩
    refine ⟨g y hyne, Finset.mem_image.mpr ⟨⟨y, hyne⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hgy : dist (g y hyne).1 y ≤ r / 4 := hg y hyne
    change dist w (g y hyne).1 ≤ r / 2
    have htri : dist w (g y hyne).1 ≤ dist w y + dist (g y hyne).1 y := by
      simpa [dist_comm] using dist_triangle w y (g y hyne).1
    linarith

/-- Stability of doubling dimension under a bi-Lipschitz distortion (`[FS20, Observation 7]`):
if `M₁` has doubling dimension `d` and `e : M₁ ≃ M₂` satisfies `dist x y ≤ dist (e x) (e y)` and
`dist (e x) (e y) ≤ t * dist x y` with `t ≤ 2`, then `M₂` has doubling dimension `2 * d`. -/
theorem hasDoublingDim_of_stretch_le_two {M₁ M₂ : Type*} [PseudoMetricSpace M₁]
    [PseudoMetricSpace M₂] {d : ℕ} (hd : HasDoublingDim M₁ d)
    (e : M₁ ≃ M₂) {t : ℝ} (ht2 : t ≤ 2)
    (hlo : ∀ x y : M₁, dist x y ≤ dist (e x) (e y))
    (hhi : ∀ x y : M₁, dist (e x) (e y) ≤ t * dist x y) :
    HasDoublingDim M₂ (2 * d) := by
  classical
  intro u r hr
  obtain ⟨Y, hYcard, hYcov⟩ := hd.exists_cover_div_two_pow (e.symm u) hr 2
  refine ⟨Y.image e, ?_, ?_⟩
  · calc
      (Y.image e).card ≤ Y.card := Finset.card_image_le
      _ ≤ (2 ^ d) ^ 2 := hYcard
      _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  · intro v hv
    rw [Metric.mem_closedBall] at hv
    have hv1 : e.symm v ∈ Metric.closedBall (e.symm u) r := by
      rw [Metric.mem_closedBall]
      have hlo' := hlo (e.symm v) (e.symm u)
      simp only [Equiv.apply_symm_apply] at hlo'
      exact hlo'.trans hv
    have hcov := hYcov hv1
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_closedBall] at hcov ⊢
    obtain ⟨y, hyY, hvy⟩ := hcov
    refine ⟨e y, Finset.mem_image_of_mem e hyY, ?_⟩
    have hhi' := hhi (e.symm v) y
    simp only [Equiv.apply_symm_apply] at hhi'
    have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h22] at hvy
    have h0 : 0 ≤ dist (e.symm v) y := dist_nonneg
    nlinarith

end Doubling

/-! ### Bounded Point Sets, Geometric Edge Weights, and Extended Shortest-Path Distances -/

section GeometricGraph

variable {X : Type*} [MetricSpace X]

/-- A finite point set `P : Finset X` is `(a, b)`-bounded if every pair of distinct points has
distance at least `a` and every pair of points has distance at most `b` (Section 1.1). -/
@[expose] def IsBoundedPointSet (P : Finset X) (a b : ℝ) : Prop :=
  (∀ u ∈ P, ∀ v ∈ P, u ≠ v → a ≤ dist u v) ∧
    (∀ u ∈ P, ∀ v ∈ P, dist u v ≤ b)

/-- Geometric edge weight `dist u v` lifted to unordered pairs `Sym2 X`. -/
@[expose] def distWeight : Sym2 X → ℝ :=
  Sym2.lift ⟨fun u v ↦ dist u v, fun u v ↦ dist_comm u v⟩

@[simp]
theorem distWeight_mk (u v : X) : distWeight (s(u, v) : Sym2 X) = dist u v := by
  simp [distWeight]

theorem distWeight_nonneg (e : Sym2 X) : 0 ≤ distWeight e := by
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

theorem distWeight_pos_of_ne {u v : X} (hne : u ≠ v) : 0 < distWeight s(u, v) := by
  rw [distWeight_mk]
  exact dist_pos.mpr hne

/-- Extended-nonnegative length of a graph walk under an edge weight `w : Sym2 V → ℝ≥0∞`. -/
def walkWeightENN {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v : V} (p : G.Walk u v) : ℝ≥0∞ :=
  (p.edges.map w).sum

@[simp]
theorem walkWeightENN_nil {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞) (u : V) :
    walkWeightENN w (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  simp [walkWeightENN]

@[simp]
theorem walkWeightENN_cons {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v x : V} (h : G.Adj u v) (p : G.Walk v x) :
    walkWeightENN w (SimpleGraph.Walk.cons h p) = w s(u, v) + walkWeightENN w p := by
  simp [walkWeightENN]

theorem walkWeightENN_toWalk {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v : V} (h : G.Adj u v) : walkWeightENN w h.toWalk = w s(u, v) := by
  simp [walkWeightENN]

theorem walkWeightENN_append {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v x : V} (p : G.Walk u v) (q : G.Walk v x) :
    walkWeightENN w (p.append q) = walkWeightENN w p + walkWeightENN w q := by
  simp [walkWeightENN, SimpleGraph.Walk.edges_append]

theorem walkWeightENN_reverse {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v : V} (p : G.Walk u v) :
    walkWeightENN w p.reverse = walkWeightENN w p := by
  simp [walkWeightENN, SimpleGraph.Walk.edges_reverse]

theorem walkWeightENN_mapLe {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    (w : Sym2 V → ℝ≥0∞) {u v : V} (p : H.Walk u v) :
    walkWeightENN w (p.mapLe hHG) = walkWeightENN w p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

theorem walkWeightENN_ofReal_eq {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (p : G.Walk u v) :
    walkWeightENN (fun e ↦ ENNReal.ofReal (w e)) p =
      ENNReal.ofReal (SimpleGraph.walkLength w p) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkWeightENN_cons, ih, SimpleGraph.walkLength_cons,
      ENNReal.ofReal_add (hw h) (SimpleGraph.walkLength_nonneg w hw p)]

/-- Extended shortest-path distance `δ_G(u, v) ∈ [0, ∞]` in a weighted simple graph `(G, w)`.
Equals `⊤` precisely when `u` and `v` are disconnected in `G`. -/
noncomputable def graphDist {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0∞)
    (u v : V) : ℝ≥0∞ :=
  ⨅ p : G.Walk u v, walkWeightENN w p

/-- Geometric shortest-path distance `δ_G(u, v) ∈ [0, ∞]` in a geometric graph `G` on `X`. -/
@[expose] noncomputable def geoDist (G : SimpleGraph X) (u v : X) : ℝ≥0∞ :=
  graphDist G (fun e ↦ ENNReal.ofReal (distWeight e)) u v

theorem graphDist_le_walkWeightENN {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v : V} (p : G.Walk u v) : graphDist G w u v ≤ walkWeightENN w p :=
  iInf_le _ p

@[simp]
theorem graphDist_self {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0∞) (u : V) :
    graphDist G w u u = 0 :=
  le_antisymm ((graphDist_le_walkWeightENN w SimpleGraph.Walk.nil).trans_eq
    (walkWeightENN_nil w u)) (zero_le (a := _))

@[simp]
theorem geoDist_self (G : SimpleGraph X) (u : X) : geoDist G u u = 0 :=
  graphDist_self G _ u

theorem geoDist_eq_graphDist (G : SimpleGraph X) (u v : X) :
    geoDist G u v = graphDist G (fun e ↦ ENNReal.ofReal (distWeight e)) u v :=
  rfl

theorem graphDist_adj_le {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v : V} (h : G.Adj u v) : graphDist G w u v ≤ w s(u, v) :=
  (graphDist_le_walkWeightENN w h.toWalk).trans_eq (walkWeightENN_toWalk w h)

theorem geoDist_adj_le {G : SimpleGraph X} {u v : X} (h : G.Adj u v) :
    geoDist G u v ≤ ENNReal.ofReal (dist u v) := by
  simpa [geoDist, distWeight_mk] using
    graphDist_adj_le (G := G) (w := fun e ↦ ENNReal.ofReal (distWeight e)) h

theorem graphDist_comm {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0∞) (u v : V) :
    graphDist G w u v = graphDist G w v u := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ ?_
    exact (graphDist_le_walkWeightENN w p.reverse).trans_eq (walkWeightENN_reverse w p)
  · refine le_iInf fun p ↦ ?_
    exact (graphDist_le_walkWeightENN w p.reverse).trans_eq (walkWeightENN_reverse w p)

theorem geoDist_comm (G : SimpleGraph X) (u v : X) : geoDist G u v = geoDist G v u :=
  graphDist_comm G _ u v

theorem graphDist_anti {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    (w : Sym2 V → ℝ≥0∞) (u v : V) : graphDist G w u v ≤ graphDist H w u v := by
  refine le_iInf fun p ↦ ?_
  exact (graphDist_le_walkWeightENN w (p.mapLe hHG)).trans_eq (walkWeightENN_mapLe hHG w p)

theorem graphDist_mono_weight {V : Type*} (G : SimpleGraph V) {w₁ w₂ : Sym2 V → ℝ≥0∞}
    (hle : ∀ e ∈ G.edgeSet, w₁ e ≤ w₂ e) (u v : V) :
    graphDist G w₁ u v ≤ graphDist G w₂ u v := by
  refine le_iInf fun p ↦ (graphDist_le_walkWeightENN w₁ p).trans ?_
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkWeightENN_cons]
    exact add_le_add (hle _ (G.mem_edgeSet.mpr h)) ih

theorem graphDist_triangle {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0∞) (u v z : V) :
    graphDist G w u z ≤ graphDist G w u v + graphDist G w v z := by
  rw [graphDist, graphDist, ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [graphDist, ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  exact (graphDist_le_walkWeightENN w (p.append q)).trans_eq (walkWeightENN_append w p q)

theorem graphDist_eq_top_of_not_reachable {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ≥0∞)
    {u v : V} (h : ¬ G.Reachable u v) : graphDist G w u v = ⊤ := by
  have : IsEmpty (G.Walk u v) := ⟨fun p ↦ h ⟨p⟩⟩
  simp [graphDist]

theorem graphDist_lt_top_iff_reachable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ≥0∞}
    (hfin : ∀ e ∈ G.edgeSet, w e ≠ ⊤) {u v : V} :
    graphDist G w u v < ⊤ ↔ G.Reachable u v := by
  constructor
  · intro hlt
    by_contra hnr
    exact hlt.ne (graphDist_eq_top_of_not_reachable w hnr)
  · rintro ⟨p⟩
    refine lt_of_le_of_lt (graphDist_le_walkWeightENN w p) ?_
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [walkWeightENN_cons]
      exact ENNReal.add_lt_top.mpr ⟨(hfin _ (G.mem_edgeSet.mpr h)).lt_top, ih⟩

/-- Lower bound: any geometric walk from `u` to `v` has length at least `dist u v`. -/
theorem dist_le_walkLength_distWeight {G : SimpleGraph X} {u v : X} (p : G.Walk u v) :
    dist u v ≤ SimpleGraph.walkLength distWeight p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.walkLength_cons, distWeight_mk]
    exact (dist_triangle _ _ _).trans (by linarith)

/-- Lower bound: geometric shortest-path distance in `G` is always at least `dist u v`. -/
theorem ofReal_dist_le_geoDist (G : SimpleGraph X) (u v : X) :
    ENNReal.ofReal (dist u v) ≤ geoDist G u v := by
  refine le_iInf fun p ↦ ?_
  rw [walkWeightENN_ofReal_eq (fun _ _ _ ↦ distWeight_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (dist_le_walkLength_distWeight p)

/-- Bridge between `graphDist` and `CslibFrontier`'s `SimpleGraph.vertexDist` on finite graphs. -/
theorem graphDist_eq_ofReal_vertexDist {V : Type*} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (hr : G.Reachable u v) :
    graphDist G (fun e ↦ ENNReal.ofReal (w e)) u v =
      ENNReal.ofReal (SimpleGraph.vertexDist G w u v) := by
  obtain ⟨p₀, -, hp₀⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
  refine le_antisymm ?_ ?_
  · rw [← hp₀, ← walkWeightENN_ofReal_eq hw]
    exact graphDist_le_walkWeightENN _ p₀
  · refine le_iInf fun p ↦ ?_
    rw [walkWeightENN_ofReal_eq hw]
    exact ENNReal.ofReal_le_ofReal (SimpleGraph.vertexDist_le hw p)

private def liftWalkToSub {V : Type*} {G : SimpleGraph V} {P : Finset V}
    (hG : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ P ∧ b ∈ P) :
    ∀ {a b : V}, G.Walk a b → (ha : a ∈ P) → (hb : b ∈ P) →
      (G.comap (Subtype.val : P → V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, SimpleGraph.Walk.nil, _, _ => SimpleGraph.Walk.nil
  | _, _, SimpleGraph.Walk.cons (v := c) hadj q, _ha, hb =>
    SimpleGraph.Walk.cons (G := G.comap (Subtype.val : P → V))
      (v := ⟨c, (hG hadj).2⟩) hadj (liftWalkToSub hG q (hG hadj).2 hb)

private theorem walkLength_liftWalkToSub {V : Type*} {G : SimpleGraph V} {P : Finset V}
    (hG : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ P ∧ b ∈ P) (w : Sym2 V → ℝ) :
    ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ P) (hb : b ∈ P),
      SimpleGraph.walkLength (fun e : Sym2 P ↦ w (Sym2.map Subtype.val e))
        (liftWalkToSub hG q ha hb) = SimpleGraph.walkLength w q
  | _, _, SimpleGraph.Walk.nil, _, _ => rfl
  | _, _, SimpleGraph.Walk.cons hadj q, ha, hb => by
    simp only [liftWalkToSub, SimpleGraph.walkLength_cons]
    exact congrArg (w s(_, _) + ·) (walkLength_liftWalkToSub hG w q (hG hadj).2 hb)

private theorem walkLength_map_val {V : Type*} {G : SimpleGraph V} {P : Finset V}
    (w : Sym2 V → ℝ) (f : G.comap (Subtype.val : P → V) →g G)
    (hf : ∀ x : P, f x = x.1) :
    ∀ {a b : P} (p : (G.comap (Subtype.val : P → V)).Walk a b),
      SimpleGraph.walkLength w (p.map f) =
      SimpleGraph.walkLength (fun e : Sym2 P ↦ w (Sym2.map Subtype.val e)) p
  | _, _, SimpleGraph.Walk.nil => rfl
  | _, _, SimpleGraph.Walk.cons _ q => by
    change w s(f _, f _) + SimpleGraph.walkLength w (q.map f) =
      w s((_ : P).1, (_ : P).1) + SimpleGraph.walkLength _ q
    rw [walkLength_map_val w f hf q, hf, hf]

/-- On a graph whose edges all lie within a finite vertex set `P : Finset V`, every reachable
pair attains `graphDist` via a simple path in `G`. -/
theorem exists_isPath_walkWeightENN_eq_graphDist {V : Type*} {G : SimpleGraph V}
    {P : Finset V} (hG : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ P ∧ b ∈ P)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧
      walkWeightENN (fun e ↦ ENNReal.ofReal (w e)) p =
        graphDist G (fun e ↦ ENNReal.ofReal (w e)) u v := by
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  · have huP : u ∈ P := by
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact (huv rfl).elim
      | cons h _ => exact (hG h).1
    have hvP : v ∈ P := by
      obtain ⟨p⟩ := hr
      cases p.reverse with
      | nil => exact (huv rfl).elim
      | cons h _ => exact (hG h).1
    let GP : SimpleGraph P := G.comap Subtype.val
    let wP : Sym2 P → ℝ := fun e ↦ w (Sym2.map Subtype.val e)
    have hwP : ∀ ⦃a b : P⦄, GP.Adj a b → 0 ≤ wP s(a, b) := fun a b h ↦ hw h
    have hrP : GP.Reachable ⟨u, huP⟩ ⟨v, hvP⟩ := by
      obtain ⟨q⟩ := hr
      exact ⟨liftWalkToSub hG q huP hvP⟩
    obtain ⟨pP, hpP_path, hpP_len⟩ :=
      SimpleGraph.exists_isPath_walkLength_eq_vertexDist hwP hrP
    let emb : GP ↪g G := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
    let p : G.Walk u v := pP.map emb.toHom
    have hp_path : p.IsPath := hpP_path.map emb.injective
    refine ⟨p, hp_path, le_antisymm ?_ (graphDist_le_walkWeightENN _ p)⟩
    rw [walkWeightENN_ofReal_eq hw, walkLength_map_val w emb.toHom (fun _ ↦ rfl) pP, hpP_len]
    refine le_iInf fun q ↦ ?_
    rw [walkWeightENN_ofReal_eq hw, ← walkLength_liftWalkToSub hG w q huP hvP]
    exact ENNReal.ofReal_le_ofReal (SimpleGraph.vertexDist_le hwP (liftWalkToSub hG q huP hvP))

/-- A geometric graph `G` supported on a point set `P : Finset X` is a `t`-spanner of `P` if
`δ_G(u, v) ≤ t · dist u v` for all `u, v ∈ P` (Section 1). -/
@[expose] def IsMetricSpanner (P : Finset X) (t : ℝ) (G : SimpleGraph X) : Prop :=
  (∀ ⦃u v : X⦄, G.Adj u v → u ∈ P ∧ v ∈ P) ∧
    ∀ u ∈ P, ∀ v ∈ P, geoDist G u v ≤ ENNReal.ofReal (t * dist u v)

/-- Transitivity of metric spanners: if `S` is a `t₁`-spanner of `P` and every edge `(u, v)` of
`S` satisfies `geoDist L u v ≤ t₂ · dist u v` with `L ≤ S`, then `L` is a `(t₁ * t₂)`-spanner. -/
theorem isMetricSpanner_of_subgraph {P : Finset X} {S L : SimpleGraph X} {t₁ t₂ : ℝ}
    (ht₂ : 0 ≤ t₂) (hS : IsMetricSpanner P t₁ S) (hLS : L ≤ S)
    (hstep : ∀ ⦃u v : X⦄, S.Adj u v → geoDist L u v ≤ ENNReal.ofReal (t₂ * dist u v)) :
    IsMetricSpanner P (t₁ * t₂) L := by
  refine ⟨fun _ _ h ↦ hS.1 (hLS h), fun u hu v hv ↦ ?_⟩
  have hwalk : ∀ {a b : X} (p : S.Walk a b),
      geoDist L a b ≤
        ENNReal.ofReal t₂ * walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) p := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj p ih =>
      rw [walkWeightENN_cons, mul_add]
      refine (graphDist_triangle L _ _ _ _).trans (add_le_add ?_ ih)
      have h1 := hstep hadj
      rw [ENNReal.ofReal_mul ht₂] at h1
      simpa [geoDist, distWeight_mk] using h1
  have hr : S.Reachable u v := by
    rw [← graphDist_lt_top_iff_reachable (w := fun e ↦ ENNReal.ofReal (distWeight e))
      (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact lt_of_le_of_lt (hS.2 u hu v hv) ENNReal.ofReal_lt_top
  have hne : Nonempty (S.Walk u v) := let ⟨p⟩ := hr; ⟨p⟩
  have hle : geoDist L u v ≤ ENNReal.ofReal t₂ * geoDist S u v := by
    change geoDist L u v ≤ ENNReal.ofReal t₂ * ⨅ p : S.Walk u v, _
    rw [ENNReal.mul_iInf (by simp)]
    exact le_iInf fun p ↦ hwalk p
  calc
    geoDist L u v ≤ ENNReal.ofReal t₂ * geoDist S u v := hle
    _ ≤ ENNReal.ofReal t₂ * ENNReal.ofReal (t₁ * dist u v) := by
      gcongr
      exact hS.2 u hu v hv
    _ = ENNReal.ofReal (t₁ * t₂ * dist u v) := by
      rw [← ENNReal.ofReal_mul ht₂]
      congr 1
      ring

/-- Total geometric edge weight `∑_{e ∈ E(G)} dist(e)` of a simple graph `G` supported on a
finite point set `P`, reusing `CslibFrontier`'s `SimpleGraph.edgeWeightSum`. -/
@[expose] noncomputable def geoEdgeWeightSum (G : SimpleGraph X) : ℝ :=
  SimpleGraph.edgeWeightSum G distWeight

theorem geoEdgeWeightSum_eq_edgeWeightSum (G : SimpleGraph X) :
    geoEdgeWeightSum G = SimpleGraph.edgeWeightSum G distWeight :=
  rfl

/-- Minimum spanning tree weight of a finite point set `P : Finset X`, defined via the
complete graph `⊤ : SimpleGraph P` and `CslibFrontier`'s `SimpleGraph.IsMST`. -/
noncomputable def mstWeight (P : Finset X) : ℝ := by
  classical
  exact if hne : P.Nonempty then
    have : Nonempty P := hne.to_subtype
    have hconn : (⊤ : SimpleGraph P).Connected := SimpleGraph.connected_top
    let wP : Sym2 P → ℝ := fun e ↦ distWeight (Sym2.map Subtype.val e)
    SimpleGraph.edgeWeightSum (SimpleGraph.exists_isMST hconn wP).choose wP
  else 0

/-- Every MST of `(⊤ : SimpleGraph P)` has edge-weight sum equal to `mstWeight P`. -/
theorem edgeWeightSum_eq_mstWeight_of_isMST {P : Finset X} {T : SimpleGraph P}
    (hT : SimpleGraph.IsMST (⊤ : SimpleGraph P)
      (fun e ↦ distWeight (Sym2.map Subtype.val e)) T) :
    SimpleGraph.edgeWeightSum T (fun e ↦ distWeight (Sym2.map Subtype.val e)) =
      mstWeight P := by
  classical
  have hne : P.Nonempty := by
    have : Nonempty P := hT.1.2.1.nonempty
    exact Finset.nonempty_coe_sort.mp ‹Nonempty P›
  rw [mstWeight, dite_eq_left_of_eq_true (eq_true hne)]
  have : Nonempty P := hne.to_subtype
  let wP : Sym2 P → ℝ := fun e ↦ distWeight (Sym2.map Subtype.val e)
  have hT0 := (SimpleGraph.exists_isMST (SimpleGraph.connected_top (V := P)) wP).choose_spec
  exact le_antisymm (hT.2 _ hT0.1) (hT0.2 _ hT.1)

/-- `mstWeight P` is nonnegative. -/
theorem mstWeight_nonneg (P : Finset X) : 0 ≤ mstWeight P := by
  classical
  by_cases hne : P.Nonempty
  · rw [mstWeight, dite_eq_left_of_eq_true (eq_true hne)]
    have : Nonempty P := hne.to_subtype
    let wP : Sym2 P → ℝ := fun e ↦ distWeight (Sym2.map Subtype.val e)
    let T := (SimpleGraph.exists_isMST (SimpleGraph.connected_top (V := P)) wP).choose
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    exact Finset.sum_nonneg fun e _ ↦ distWeight_nonneg _
  · rw [mstWeight, dite_eq_right_of_eq_false (eq_false hne)]

/-- Every spanning tree of `P` has total weight at least `mstWeight P`. -/
theorem mstWeight_le_of_isSpanningTree {P : Finset X} {T : SimpleGraph P}
    (hT : SimpleGraph.IsSpanningTree (⊤ : SimpleGraph P) T) :
    mstWeight P ≤
      SimpleGraph.edgeWeightSum T (fun e ↦ distWeight (Sym2.map Subtype.val e)) := by
  classical
  have : Nonempty P := hT.2.1.nonempty
  have hne : P.Nonempty := Finset.nonempty_coe_sort.mp ‹Nonempty P›
  rw [mstWeight, dite_eq_left_of_eq_true (eq_true hne)]
  let wP : Sym2 P → ℝ := fun e ↦ distWeight (Sym2.map Subtype.val e)
  have hT0 := (SimpleGraph.exists_isMST (SimpleGraph.connected_top (V := P)) wP).choose_spec
  exact hT0.2 T hT

/-- `HasLightness P L C`: a geometric graph `L` on `P` has lightness at most `C` if
`w(L) ≤ C · w(MST(P))` (Section 1; avoids division by zero when `|P| ≤ 1`). -/
@[expose] def HasLightness (P : Finset X) (L : SimpleGraph X) (C : ℝ) : Prop :=
  geoEdgeWeightSum L ≤ C * mstWeight P

theorem hasLightness_iff {P : Finset X} {L : SimpleGraph X} {C : ℝ} :
    HasLightness P L C ↔ geoEdgeWeightSum L ≤ C * mstWeight P :=
  Iff.rfl

end GeometricGraph

end Papers.arxiv_2603_23490
