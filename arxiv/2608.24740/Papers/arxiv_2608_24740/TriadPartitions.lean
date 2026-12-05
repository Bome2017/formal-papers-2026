module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2608_24740.BipartiteRegularity
public import Papers.arxiv_2608_24740.ConspiracyRemoval
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triads, Hypergraph Regularity, Equitable Partitions, and Quintuple Systems

This module formalizes cherry-partite graphs (`TriadGraph`), two-edge triad paths (`triadPaths`),
supported hyperedges and triad densities (`supportedEdges`, `supportedEdgeCount`, `triadDensity`),
sparse hypergraph regularity (`IsTriadRegular`, `IsTriadSelfRegular`), vertex-and-pair equitable
partitions (`VertexPairPartition`, `IsPairPartition`, `IsEquitablePartition`), crowded and reduced
quintuple systems (`crowdedQuintuples`, `reducedQuintuples`), and family refinements
(`IsFinerThan`, `RefinesFamily`) for `arXiv:2608.24740v1`
(`sparse-removal.tex`), proved under standard Lean axioms.

## Main declarations

- **Triads and dense two-path bounds**: `TriadGraph`, `TriadGraph.IsDisjoint`,
  `TriadGraph.IsSubtriad`, `triadPaths`, `card_triadPaths_eq_sum_middle`,
  `card_triadPaths_ge_of_regular`, and `card_triadPaths_le_of_regular`.
- **Supported hyperedges and hypergraph regularity**: `supportedEdges`, `supportedEdgeCount`,
  `triadDensity`, `IsTriadRegular`, and `IsTriadSelfRegular`.
- **Equitable partitions and quintuple systems**: `VertexPairPartition`, `IsPairPartition`,
  `IsEquitablePartition`, `VertexPairPartition.triadOf`, `crowdedQuintuples`,
  `isQuintupleSystem_crowdedQuintuples`, `reducedQuintuples`, and
  `isQuintupleSystem_reducedQuintuples`.
- **Subset-family refinements**: `IsFinerThan`, `RefinesFamily`, and
  `VertexPairPartition.pairEdgeFamily`.

## Source correspondence

- Section 2 (`sparse-removal.tex`, lines 460–614):
  - Definition 2.1: `VertexPairPartition`, `IsPairPartition`,
    `IsEquitablePartition`, `VertexPairPartition.triadOf`.
  - Definition 2.2: `IsTriadRegular`, `IsTriadSelfRegular`.
  - Definition 2.5: `crowdedQuintuples`, `reducedQuintuples`.
  - Dense triad path bounds: `card_triadPaths_ge_of_regular`, `card_triadPaths_le_of_regular`.
- Section 6 (`sparse-removal.tex`, lines 1736–1798): `IsFinerThan`, `RefinesFamily`,
  `VertexPairPartition.pairEdgeFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Triads, Two-Edge Paths, and Dense Triad Counting -/

section Triads

variable {V : Type*}

/-- A cherry-partite graph (triad) on vertex classes `(X, Y, Z)` equipped with left bipartite
graph `leftGraph` on `(X, Y)` and right bipartite graph `rightGraph` on `(Y, Z)`. -/
structure TriadGraph (V : Type*) where
  /-- Left vertex class `X`. -/
  X : Finset V
  /-- Middle vertex class `Y`. -/
  Y : Finset V
  /-- Right vertex class `Z`. -/
  Z : Finset V
  /-- Left bipartite graph between `X` and `Y`. -/
  leftGraph : SimpleGraph V
  /-- Right bipartite graph between `Y` and `Z`. -/
  rightGraph : SimpleGraph V

/-- Pairwise disjointness of the three vertex classes `(P.X, P.Y, P.Z)` of a `TriadGraph`. -/
def TriadGraph.IsDisjoint (P : TriadGraph V) : Prop :=
  Disjoint P.X P.Y ∧ Disjoint P.X P.Z ∧ Disjoint P.Y P.Z

/-- Definitional unfolding of `TriadGraph.IsDisjoint`. -/
theorem TriadGraph.isDisjoint_def (P : TriadGraph V) :
    P.IsDisjoint = (Disjoint P.X P.Y ∧ Disjoint P.X P.Z ∧ Disjoint P.Y P.Z) := by rfl

/-- Characterization of `TriadGraph.IsDisjoint`. -/
@[simp] theorem TriadGraph.isDisjoint_iff {P : TriadGraph V} :
    P.IsDisjoint ↔ Disjoint P.X P.Y ∧ Disjoint P.X P.Z ∧ Disjoint P.Y P.Z := by rfl

/-- `Q` is a cherry-partite subgraph of `P` on the same vertex classes `(P.X, P.Y, P.Z)`. -/
def TriadGraph.IsSubtriad (Q P : TriadGraph V) : Prop :=
  Q.X = P.X ∧ Q.Y = P.Y ∧ Q.Z = P.Z ∧
    (∀ x ∈ P.X, ∀ y ∈ P.Y, Q.leftGraph.Adj x y → P.leftGraph.Adj x y) ∧
    (∀ y ∈ P.Y, ∀ z ∈ P.Z, Q.rightGraph.Adj y z → P.rightGraph.Adj y z)

/-- Definitional unfolding of `TriadGraph.IsSubtriad`. -/
theorem TriadGraph.isSubtriad_def (Q P : TriadGraph V) :
    Q.IsSubtriad P =
      (Q.X = P.X ∧ Q.Y = P.Y ∧ Q.Z = P.Z ∧
        (∀ x ∈ P.X, ∀ y ∈ P.Y, Q.leftGraph.Adj x y → P.leftGraph.Adj x y) ∧
        (∀ y ∈ P.Y, ∀ z ∈ P.Z, Q.rightGraph.Adj y z → P.rightGraph.Adj y z)) := by rfl

/-- Characterization of `TriadGraph.IsSubtriad`. -/
@[simp] theorem TriadGraph.isSubtriad_iff {Q P : TriadGraph V} :
    Q.IsSubtriad P ↔
      Q.X = P.X ∧ Q.Y = P.Y ∧ Q.Z = P.Z ∧
        (∀ x ∈ P.X, ∀ y ∈ P.Y, Q.leftGraph.Adj x y → P.leftGraph.Adj x y) ∧
        (∀ y ∈ P.Y, ∀ z ∈ P.Z, Q.rightGraph.Adj y z → P.rightGraph.Adj y z) := by rfl

/-- Reflexivity of `TriadGraph.IsSubtriad`. -/
theorem TriadGraph.IsSubtriad.refl (P : TriadGraph V) : P.IsSubtriad P :=
  isSubtriad_iff.mpr ⟨rfl, rfl, rfl, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h⟩

/-- Transitivity of `TriadGraph.IsSubtriad`. -/
theorem TriadGraph.IsSubtriad.trans {R Q P : TriadGraph V}
    (hRQ : R.IsSubtriad Q) (hQP : Q.IsSubtriad P) : R.IsSubtriad P := by
  rcases isSubtriad_iff.mp hRQ with ⟨hX₁, hY₁, hZ₁, hL₁, hR₁⟩
  rcases isSubtriad_iff.mp hQP with ⟨hX₂, hY₂, hZ₂, hL₂, hR₂⟩
  refine isSubtriad_iff.mpr ⟨hX₁.trans hX₂, hY₁.trans hY₂, hZ₁.trans hZ₂, ?_, ?_⟩
  · intro x hx y hy hadj
    exact hL₂ x hx y hy (hL₁ x (hX₂.symm ▸ hx) y (hY₂.symm ▸ hy) hadj)
  · intro y hy z hz hadj
    exact hR₂ y hy z hz (hR₁ y (hY₂.symm ▸ hy) z (hZ₂.symm ▸ hz) hadj)

/-- Ordered two-edge paths `{(x, y, z) ∈ X × Y × Z : xy ∈ E_left, yz ∈ E_right}` of a
`TriadGraph`. -/
noncomputable def triadPaths (P : TriadGraph V) : Finset (V × V × V) := by
  classical
  exact (P.X ×ˢ P.Y ×ˢ P.Z).filter fun t ↦
    P.leftGraph.Adj t.1 t.2.1 ∧ P.rightGraph.Adj t.2.1 t.2.2

/-- Explicit formula for `triadPaths P`. -/
theorem triadPaths_def (P : TriadGraph V) [DecidableRel P.leftGraph.Adj]
    [DecidableRel P.rightGraph.Adj] :
    triadPaths P = (P.X ×ˢ P.Y ×ˢ P.Z).filter fun t ↦
      P.leftGraph.Adj t.1 t.2.1 ∧ P.rightGraph.Adj t.2.1 t.2.2 := by
  unfold triadPaths
  congr!

/-- Membership characterization for `triadPaths P`. -/
@[simp] theorem mem_triadPaths_iff {P : TriadGraph V} {t : V × V × V} :
    t ∈ triadPaths P ↔
      t.1 ∈ P.X ∧ t.2.1 ∈ P.Y ∧ t.2.2 ∈ P.Z ∧
        P.leftGraph.Adj t.1 t.2.1 ∧ P.rightGraph.Adj t.2.1 t.2.2 := by
  classical
  rw [triadPaths_def, mem_filter, mem_product, mem_product]
  tauto

/-- Tuple membership characterization for `triadPaths P`. -/
theorem mk_mem_triadPaths_iff {P : TriadGraph V} {x y z : V} :
    (x, y, z) ∈ triadPaths P ↔
      x ∈ P.X ∧ y ∈ P.Y ∧ z ∈ P.Z ∧ P.leftGraph.Adj x y ∧ P.rightGraph.Adj y z :=
  mem_triadPaths_iff

/-- Subtriads have subsets of `triadPaths`. -/
theorem triadPaths_subset_of_isSubtriad {Q P : TriadGraph V} (h : Q.IsSubtriad P) :
    triadPaths Q ⊆ triadPaths P := by
  rcases TriadGraph.isSubtriad_iff.mp h with ⟨hX, hY, hZ, hL, hR⟩
  intro t ht
  rw [mem_triadPaths_iff] at ht ⊢
  rw [hX, hY, hZ] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2.1, hL t.1 ht.1 t.2.1 ht.2.1 ht.2.2.2.1,
    hR t.2.1 ht.2.1 t.2.2 ht.2.2.1 ht.2.2.2.2⟩

/-- Monotonicity of `#(triadPaths ·)` under `IsSubtriad`. -/
theorem card_triadPaths_le_of_isSubtriad {Q P : TriadGraph V} (h : Q.IsSubtriad P) :
    #(triadPaths Q) ≤ #(triadPaths P) :=
  card_le_card (triadPaths_subset_of_isSubtriad h)

/-- Decomposition `#(triadPaths P) = ∑ y ∈ P.Y, e_left(P.X, {y}) * e_right({y}, P.Z)`. -/
theorem card_triadPaths_eq_sum_middle (P : TriadGraph V) :
    #(triadPaths P) =
      ∑ y ∈ P.Y, bipEdgeCount P.leftGraph P.X {y} * bipEdgeCount P.rightGraph {y} P.Z := by
  classical
  have hbij : #(triadPaths P) =
      ∑ y ∈ P.Y, #((P.X.filter (P.leftGraph.Adj · y)) ×ˢ (P.Z.filter (P.rightGraph.Adj y))) := by
    rw [← card_sigma]
    refine card_bij (fun t _ ↦ ⟨t.2.1, (t.1, t.2.2)⟩) (fun t ht ↦ ?_)
      (fun t₁ _ t₂ _ hEq ↦ ?_) (fun s hs ↦ ?_)
    · rw [mem_triadPaths_iff] at ht
      rw [mem_sigma, mem_product, mem_filter, mem_filter]
      exact ⟨ht.2.1, ⟨ht.1, ht.2.2.2.1⟩, ⟨ht.2.2.1, ht.2.2.2.2⟩⟩
    · rcases t₁ with ⟨x₁, y₁, z₁⟩
      rcases t₂ with ⟨x₂, y₂, z₂⟩
      have hy : y₁ = y₂ := congrArg Sigma.fst hEq
      subst hy
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hEq
      rw [hEq.2.1, hEq.2.2]
    · rcases s with ⟨y, x, z⟩
      rw [mem_sigma, mem_product, mem_filter, mem_filter] at hs
      refine ⟨(x, y, z), ?_, rfl⟩
      rw [mk_mem_triadPaths_iff]
      exact ⟨hs.2.1.1, hs.1, hs.2.2.1, hs.2.1.2, hs.2.2.2⟩
  rw [hbij]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [card_product, bipEdgeCount_singleton_right, bipEdgeCount_singleton_left]

/-- Lower bound on `#(triadPaths P)` when `P.leftGraph` and `P.rightGraph` are
`(ε, 1 / ℓ)`-regular (`1 ≤ ℓ`). -/
theorem card_triadPaths_ge_of_regular {P : TriadGraph V} {ε : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hL : IsBipartiteRegular P.leftGraph P.X P.Y ε (1 / (ℓ : ℝ)))
    (hR : IsBipartiteRegular P.rightGraph P.Y P.Z ε (1 / (ℓ : ℝ))) :
    (1 / (ℓ : ℝ) ^ 2 - 2 * ε / (ℓ : ℝ)) * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) ≤
      (#(triadPaths P) : ℝ) := by
  classical
  rw [isBipartiteRegular_iff] at hL hR
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  let a : V → ℝ := fun y ↦ (bipEdgeCount P.leftGraph P.X {y} : ℝ)
  let b : V → ℝ := fun y ↦ (bipEdgeCount P.rightGraph {y} P.Z : ℝ)
  let u : V → ℝ := fun y ↦ max (1 / (ℓ : ℝ) * (#P.X : ℝ) - a y) 0
  let v : V → ℝ := fun y ↦ max (1 / (ℓ : ℝ) * (#P.Z : ℝ) - b y) 0
  have hsum_mid : (#(triadPaths P) : ℝ) = ∑ y ∈ P.Y, a y * b y := by
    rw [card_triadPaths_eq_sum_middle, Nat.cast_sum]
    exact sum_congr rfl fun y _ ↦ by simp [a, b]
  have hpt : ∀ y ∈ P.Y,
      1 / (ℓ : ℝ) ^ 2 * (#P.X : ℝ) * (#P.Z : ℝ) -
          1 / (ℓ : ℝ) * (#P.Z : ℝ) * u y - 1 / (ℓ : ℝ) * (#P.X : ℝ) * v y ≤
        a y * b y := by
    intro y _
    have ha0 : 0 ≤ a y := Nat.cast_nonneg _
    have hb0 : 0 ≤ b y := Nat.cast_nonneg _
    have hu0 : 0 ≤ u y := le_max_right _ _
    have hv0 : 0 ≤ v y := le_max_right _ _
    have hau : 1 / (ℓ : ℝ) * (#P.X : ℝ) - u y ≤ a y := by
      have : 1 / (ℓ : ℝ) * (#P.X : ℝ) - a y ≤ u y := le_max_left _ _
      linarith
    have hbv : 1 / (ℓ : ℝ) * (#P.Z : ℝ) - v y ≤ b y := by
      have : 1 / (ℓ : ℝ) * (#P.Z : ℝ) - b y ≤ v y := le_max_left _ _
      linarith
    have hau_nn : 0 ≤ 1 / (ℓ : ℝ) * (#P.X : ℝ) - u y := by
      rcases max_cases (1 / (ℓ : ℝ) * (#P.X : ℝ) - a y) 0 with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · simp only [u, hEq]; linarith
      · simp only [u, hEq, sub_zero]; positivity
    have hbv_nn : 0 ≤ 1 / (ℓ : ℝ) * (#P.Z : ℝ) - v y := by
      rcases max_cases (1 / (ℓ : ℝ) * (#P.Z : ℝ) - b y) 0 with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · simp only [v, hEq]; linarith
      · simp only [v, hEq, sub_zero]; positivity
    have hprod :
        (1 / (ℓ : ℝ) * (#P.X : ℝ) - u y) * (1 / (ℓ : ℝ) * (#P.Z : ℝ) - v y) ≤ a y * b y :=
      mul_le_mul hau hbv hbv_nn ha0
    have huv : 0 ≤ u y * v y := mul_nonneg hu0 hv0
    have hexp :
        (1 / (ℓ : ℝ) * (#P.X : ℝ) - u y) * (1 / (ℓ : ℝ) * (#P.Z : ℝ) - v y) =
          1 / (ℓ : ℝ) ^ 2 * (#P.X : ℝ) * (#P.Z : ℝ) -
            1 / (ℓ : ℝ) * (#P.Z : ℝ) * u y - 1 / (ℓ : ℝ) * (#P.X : ℝ) * v y + u y * v y := by
      ring
    linarith
  have hu_sum : ∑ y ∈ P.Y, u y ≤ ε * (#P.X : ℝ) * (#P.Y : ℝ) := by
    let Y_low := P.Y.filter fun y ↦ a y ≤ 1 / (ℓ : ℝ) * (#P.X : ℝ)
    have hfilter : ∑ y ∈ P.Y, u y = ∑ y ∈ Y_low, (1 / (ℓ : ℝ) * (#P.X : ℝ) - a y) := by
      rw [sum_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · exact max_eq_left (sub_nonneg.mpr hy)
      · exact max_eq_right (by linarith)
    have hsum_a : ∑ y ∈ Y_low, a y = (bipEdgeCount P.leftGraph P.X Y_low : ℝ) := by
      rw [bipEdgeCount_sum_right P.leftGraph P.X Y_low, Nat.cast_sum]
    have hlow := (abs_le.mp (hL P.X Subset.rfl Y_low (filter_subset _ P.Y))).1
    rw [hfilter, sum_sub_distrib, sum_const, nsmul_eq_mul, hsum_a]
    linarith
  have hv_sum : ∑ y ∈ P.Y, v y ≤ ε * (#P.Y : ℝ) * (#P.Z : ℝ) := by
    let Y_low := P.Y.filter fun y ↦ b y ≤ 1 / (ℓ : ℝ) * (#P.Z : ℝ)
    have hfilter : ∑ y ∈ P.Y, v y = ∑ y ∈ Y_low, (1 / (ℓ : ℝ) * (#P.Z : ℝ) - b y) := by
      rw [sum_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · exact max_eq_left (sub_nonneg.mpr hy)
      · exact max_eq_right (by linarith)
    have hsum_b : ∑ y ∈ Y_low, b y = (bipEdgeCount P.rightGraph Y_low P.Z : ℝ) := by
      rw [bipEdgeCount_sum_left P.rightGraph Y_low P.Z, Nat.cast_sum]
    have hlow := (abs_le.mp (hR Y_low (filter_subset _ P.Y) P.Z Subset.rfl)).1
    rw [hfilter, sum_sub_distrib, sum_const, nsmul_eq_mul, hsum_b]
    linarith
  rw [hsum_mid]
  have hsum_pt := sum_le_sum hpt
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at hsum_pt
  have hcZ : 0 ≤ 1 / (ℓ : ℝ) * (#P.Z : ℝ) := by positivity
  have hcX : 0 ≤ 1 / (ℓ : ℝ) * (#P.X : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hu_sum hcZ
  have h2 := mul_le_mul_of_nonneg_left hv_sum hcX
  have hgoal_eq :
      (#P.Y : ℝ) * (1 / (ℓ : ℝ) ^ 2 * (#P.X : ℝ) * (#P.Z : ℝ)) -
          1 / (ℓ : ℝ) * (#P.Z : ℝ) * (ε * (#P.X : ℝ) * (#P.Y : ℝ)) -
          1 / (ℓ : ℝ) * (#P.X : ℝ) * (ε * (#P.Y : ℝ) * (#P.Z : ℝ)) =
        (1 / (ℓ : ℝ) ^ 2 - 2 * ε / (ℓ : ℝ)) * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
    ring
  linarith

/-- Upper bound on `#(triadPaths P)` when `P.leftGraph` and `P.rightGraph` are
`(ε, 1 / ℓ)`-regular (`1 ≤ ℓ`). -/
theorem card_triadPaths_le_of_regular {P : TriadGraph V} {ε : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hL : IsBipartiteRegular P.leftGraph P.X P.Y ε (1 / (ℓ : ℝ)))
    (hR : IsBipartiteRegular P.rightGraph P.Y P.Z ε (1 / (ℓ : ℝ))) :
    (#(triadPaths P) : ℝ) ≤
      (1 / (ℓ : ℝ) ^ 2 + 2 * ε) * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
  classical
  rw [isBipartiteRegular_iff] at hL hR
  have hεXY : 0 ≤ ε * (#P.X : ℝ) * (#P.Y : ℝ) := by
    have h0 := hL ∅ (empty_subset _) ∅ (empty_subset _)
    simpa using (abs_nonneg _).trans h0
  let N_Y : V → Finset V := fun x ↦ P.Y.filter (P.leftGraph.Adj x)
  have hsum_left : #(triadPaths P) = ∑ x ∈ P.X, bipEdgeCount P.rightGraph (N_Y x) P.Z := by
    rw [card_triadPaths_eq_sum_middle]
    have hlhs : ∀ y ∈ P.Y,
        bipEdgeCount P.leftGraph P.X {y} * bipEdgeCount P.rightGraph {y} P.Z =
          ∑ x ∈ P.X, if P.leftGraph.Adj x y then bipEdgeCount P.rightGraph {y} P.Z else 0 := by
      intro y _
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 1
      exact bipEdgeCount_singleton_right P.leftGraph P.X y
    rw [sum_congr rfl hlhs, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter, ← bipEdgeCount_sum_left P.rightGraph (N_Y x) P.Z]
  have hsumR : (#(triadPaths P) : ℝ) = ∑ x ∈ P.X, (bipEdgeCount P.rightGraph (N_Y x) P.Z : ℝ) := by
    exact_mod_cast hsum_left
  rw [hsumR]
  have hstep : ∀ x ∈ P.X,
      (bipEdgeCount P.rightGraph (N_Y x) P.Z : ℝ) ≤
        1 / (ℓ : ℝ) * (#(N_Y x) : ℝ) * (#P.Z : ℝ) + ε * (#P.Y : ℝ) * (#P.Z : ℝ) := by
    intro x _
    have h := (abs_le.mp (hR (N_Y x) (filter_subset _ P.Y) P.Z Subset.rfl)).2
    linarith
  have hsumN : (∑ x ∈ P.X, (#(N_Y x) : ℝ)) = (bipEdgeCount P.leftGraph P.X P.Y : ℝ) := by
    have hN : bipEdgeCount P.leftGraph P.X P.Y = ∑ x ∈ P.X, #(N_Y x) := by
      rw [bipEdgeCount_sum_left]
      exact sum_congr rfl fun x _ ↦ bipEdgeCount_singleton_left P.leftGraph x P.Y
    exact_mod_cast hN.symm
  have hXY_up :
      (bipEdgeCount P.leftGraph P.X P.Y : ℝ) ≤
        1 / (ℓ : ℝ) * (#P.X : ℝ) * (#P.Y : ℝ) + ε * (#P.X : ℝ) * (#P.Y : ℝ) := by
    have h := (abs_le.mp (hL P.X Subset.rfl P.Y Subset.rfl)).2
    linarith
  have hd1 : (1 : ℝ) / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hℓ) (by positivity)
  calc
    ∑ x ∈ P.X, (bipEdgeCount P.rightGraph (N_Y x) P.Z : ℝ)
      ≤ ∑ x ∈ P.X, (1 / (ℓ : ℝ) * (#(N_Y x) : ℝ) * (#P.Z : ℝ) + ε * (#P.Y : ℝ) * (#P.Z : ℝ)) :=
        sum_le_sum hstep
    _ = 1 / (ℓ : ℝ) * (#P.Z : ℝ) * (∑ x ∈ P.X, (#(N_Y x) : ℝ)) +
          (#P.X : ℝ) * (ε * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        congr 1
        rw [← sum_mul, ← mul_sum]
        ring
    _ = 1 / (ℓ : ℝ) * (#P.Z : ℝ) * (bipEdgeCount P.leftGraph P.X P.Y : ℝ) +
          ε * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
        rw [hsumN]; ring
    _ ≤ 1 / (ℓ : ℝ) * (#P.Z : ℝ) *
          (1 / (ℓ : ℝ) * (#P.X : ℝ) * (#P.Y : ℝ) + ε * (#P.X : ℝ) * (#P.Y : ℝ)) +
          ε * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
        have hc : 0 ≤ 1 / (ℓ : ℝ) * (#P.Z : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hXY_up hc]
    _ = (1 / (ℓ : ℝ) ^ 2 + (1 + 1 / (ℓ : ℝ)) * ε) * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
        ring
    _ ≤ (1 / (ℓ : ℝ) ^ 2 + 2 * ε) * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
        have hεXYZ : 0 ≤ ε * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) := by
          have : ε * ((#P.X : ℝ) * (#P.Y : ℝ) * (#P.Z : ℝ)) =
              (ε * (#P.X : ℝ) * (#P.Y : ℝ)) * (#P.Z : ℝ) := by ring
          rw [this]
          exact mul_nonneg hεXY (Nat.cast_nonneg _)
        nlinarith

end Triads

/-! ### 2. Supported Hyperedges, Triad Density, and Sparse Hypergraph Regularity -/

section TriadRegularity

variable {V : Type*}

/-- Hyperedges of `H` supported by a triad `P`:
`{e ∈ E(H) : ∃ (x, y, z) ∈ triadPaths P, {x, y, z} = e}`. -/
noncomputable def supportedEdges [DecidableEq V] (H : UniformHypergraph 3 V)
    (P : TriadGraph V) : Finset (Finset V) :=
  H.edges.filter fun e ↦ ∃ t ∈ triadPaths P, ({t.1, t.2.1, t.2.2} : Finset V) = e

/-- Explicit formula for `supportedEdges H P`. -/
theorem supportedEdges_def [DecidableEq V] (H : UniformHypergraph 3 V) (P : TriadGraph V) :
    supportedEdges H P =
      H.edges.filter fun e ↦ ∃ t ∈ triadPaths P, ({t.1, t.2.1, t.2.2} : Finset V) = e := by rfl

/-- Membership characterization for `supportedEdges H P`. -/
@[simp] theorem mem_supportedEdges_iff [DecidableEq V] {H : UniformHypergraph 3 V}
    {P : TriadGraph V} {e : Finset V} :
    e ∈ supportedEdges H P ↔
      e ∈ H.edges ∧ ∃ x y z, (x, y, z) ∈ triadPaths P ∧ ({x, y, z} : Finset V) = e := by
  rw [supportedEdges_def, mem_filter]
  simp [Prod.exists]

/-- Every supported hyperedge is a hyperedge of `H`. -/
theorem supportedEdges_subset_edges [DecidableEq V] (H : UniformHypergraph 3 V)
    (P : TriadGraph V) : supportedEdges H P ⊆ H.edges := by
  rw [supportedEdges_def]
  exact filter_subset _ _

/-- Number `#(supportedEdges H P)` of hyperedges of `H` supported by `P`. -/
noncomputable def supportedEdgeCount [DecidableEq V] (H : UniformHypergraph 3 V)
    (P : TriadGraph V) : ℕ :=
  #(supportedEdges H P)

/-- Definitional unfolding of `supportedEdgeCount H P`. -/
theorem supportedEdgeCount_def [DecidableEq V] (H : UniformHypergraph 3 V) (P : TriadGraph V) :
    supportedEdgeCount H P = #(supportedEdges H P) := by rfl

/-- `supportedEdges H P` is the unordered-triple image of the hyperedge-supporting paths in
`triadPaths P`. -/
theorem supportedEdges_eq_image_filter_triadPaths [DecidableEq V] (H : UniformHypergraph 3 V)
    (P : TriadGraph V) :
    supportedEdges H P =
      ((triadPaths P).filter fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges).image
        fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) := by
  ext e
  simp only [mem_supportedEdges_iff, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨he, x, y, z, ht, rfl⟩
    exact ⟨x, y, z, ⟨ht, he⟩, rfl⟩
  · rintro ⟨x, y, z, ⟨ht, he⟩, rfl⟩
    exact ⟨he, x, y, z, ht, rfl⟩

/-- When `P.IsDisjoint`, `supportedEdgeCount H P` equals the number of ordered triples in
`triadPaths P` forming a hyperedge of `H`. -/
theorem supportedEdgeCount_eq_card_filter_triadPaths [DecidableEq V]
    (H : UniformHypergraph 3 V) {P : TriadGraph V} (hP : P.IsDisjoint) :
    supportedEdgeCount H P =
      #((triadPaths P).filter fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) := by
  rcases TriadGraph.isDisjoint_iff.mp hP with ⟨hXY, hXZ, hYZ⟩
  rw [supportedEdgeCount_def, supportedEdges_eq_image_filter_triadPaths]
  refine card_image_of_injOn fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_
  have hp₁ := mem_triadPaths_iff.mp (mem_filter.mp ht₁).1
  have hp₂ := mem_triadPaths_iff.mp (mem_filter.mp ht₂).1
  have hx : t₁.1 = t₂.1 := by
    have hmem : t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset V) := hEq ▸ mem_insert_self _ _
    rcases mem_insert.mp hmem with h | h
    · exact h
    · rcases mem_insert.mp h with h | h
      · exfalso; exact Finset.disjoint_left.mp hXY hp₁.1 (h ▸ hp₂.2.1)
      · exfalso; exact Finset.disjoint_left.mp hXZ hp₁.1 (mem_singleton.mp h ▸ hp₂.2.2.1)
  have hy : t₁.2.1 = t₂.2.1 := by
    have hmem : t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset V) :=
      hEq ▸ mem_insert_of_mem (mem_insert_self _ _)
    rcases mem_insert.mp hmem with h | h
    · exfalso; exact Finset.disjoint_right.mp hXY hp₁.2.1 (h ▸ hp₂.1)
    · rcases mem_insert.mp h with h | h
      · exact h
      · exfalso; exact Finset.disjoint_left.mp hYZ hp₁.2.1 (mem_singleton.mp h ▸ hp₂.2.2.1)
  have hz : t₁.2.2 = t₂.2.2 := by
    have hmem : t₁.2.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset V) :=
      hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    rcases mem_insert.mp hmem with h | h
    · exfalso; exact Finset.disjoint_right.mp hXZ hp₁.2.2.1 (h ▸ hp₂.1)
    · rcases mem_insert.mp h with h | h
      · exfalso; exact Finset.disjoint_right.mp hYZ hp₁.2.2.1 (h ▸ hp₂.2.1)
      · exact mem_singleton.mp h
  exact Prod.ext hx (Prod.ext hy hz)

/-- `supportedEdgeCount H P` never exceeds `#(triadPaths P)`. -/
theorem supportedEdgeCount_le_card_triadPaths [DecidableEq V] (H : UniformHypergraph 3 V)
    (P : TriadGraph V) : supportedEdgeCount H P ≤ #(triadPaths P) := by
  rw [supportedEdgeCount_def, supportedEdges_eq_image_filter_triadPaths]
  exact card_image_le.trans (card_filter_le _ _)

/-- Monotonicity of `supportedEdgeCount` in the hypergraph `H`. -/
theorem supportedEdgeCount_mono_edges [DecidableEq V] {H₁ H₂ : UniformHypergraph 3 V}
    (h : H₁.edges ⊆ H₂.edges) (P : TriadGraph V) :
    supportedEdgeCount H₁ P ≤ supportedEdgeCount H₂ P := by
  rw [supportedEdgeCount_def, supportedEdgeCount_def, supportedEdges_def, supportedEdges_def]
  exact card_le_card (filter_subset_filter _ h)

/-- Density `supportedEdgeCount H P / #(triadPaths P)` of `H` on `P`, equal to `0` when
`triadPaths P` is empty. -/
noncomputable def triadDensity [DecidableEq V] (H : UniformHypergraph 3 V)
    (P : TriadGraph V) : ℝ :=
  (supportedEdgeCount H P : ℝ) / (#(triadPaths P) : ℝ)

/-- Definitional unfolding of `triadDensity H P`. -/
theorem triadDensity_def [DecidableEq V] (H : UniformHypergraph 3 V) (P : TriadGraph V) :
    triadDensity H P = (supportedEdgeCount H P : ℝ) / (#(triadPaths P) : ℝ) := by rfl

/-- `triadDensity H P` is nonnegative. -/
theorem triadDensity_nonneg [DecidableEq V] (H : UniformHypergraph 3 V) (P : TriadGraph V) :
    0 ≤ triadDensity H P := by
  rw [triadDensity_def]
  positivity

/-- `triadDensity H P` is at most `1`. -/
theorem triadDensity_le_one [DecidableEq V] (H : UniformHypergraph 3 V) (P : TriadGraph V) :
    triadDensity H P ≤ 1 := by
  rw [triadDensity_def]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast supportedEdgeCount_le_card_triadPaths H P

/-- Convention `triadDensity H P = 0` when `triadPaths P = ∅`. -/
@[simp] theorem triadDensity_of_triadPaths_empty [DecidableEq V] (H : UniformHypergraph 3 V)
    {P : TriadGraph V} (h : triadPaths P = ∅) : triadDensity H P = 0 := by
  simp [triadDensity_def, h]

/-- `(δ, d, p)`-regularity of a `3`-uniform hypergraph `H` with respect to a triad `P`:
every subtriad `Q` of `P` with `δ * #(triadPaths P) ≤ #(triadPaths Q)` satisfies
`|triadDensity H Q - d| ≤ δ * p`. -/
def IsTriadRegular [DecidableEq V] (H : UniformHypergraph 3 V) (δ d p : ℝ)
    (P : TriadGraph V) : Prop :=
  ∀ Q : TriadGraph V, Q.IsSubtriad P →
    δ * (#(triadPaths P) : ℝ) ≤ (#(triadPaths Q) : ℝ) →
    |triadDensity H Q - d| ≤ δ * p

/-- Definitional unfolding of `IsTriadRegular`. -/
theorem isTriadRegular_def [DecidableEq V] (H : UniformHypergraph 3 V) (δ d p : ℝ)
    (P : TriadGraph V) :
    IsTriadRegular H δ d p P =
      (∀ Q : TriadGraph V, Q.IsSubtriad P →
        δ * (#(triadPaths P) : ℝ) ≤ (#(triadPaths Q) : ℝ) →
        |triadDensity H Q - d| ≤ δ * p) := by rfl

/-- Characterization of `IsTriadRegular H δ d p P`. -/
@[simp] theorem isTriadRegular_iff [DecidableEq V] {H : UniformHypergraph 3 V}
    {δ d p : ℝ} {P : TriadGraph V} :
    IsTriadRegular H δ d p P ↔
      ∀ Q : TriadGraph V, Q.IsSubtriad P →
        δ * (#(triadPaths P) : ℝ) ≤ (#(triadPaths Q) : ℝ) →
        |triadDensity H Q - d| ≤ δ * p := by rfl

/-- `(δ, p)`-regularity of `H` with respect to `P`, defined as `(δ, d, p)`-regularity with
`d = triadDensity H P`. -/
def IsTriadSelfRegular [DecidableEq V] (H : UniformHypergraph 3 V) (δ p : ℝ)
    (P : TriadGraph V) : Prop :=
  IsTriadRegular H δ (triadDensity H P) p P

/-- Definitional unfolding of `IsTriadSelfRegular`. -/
theorem isTriadSelfRegular_def [DecidableEq V] (H : UniformHypergraph 3 V) (δ p : ℝ)
    (P : TriadGraph V) :
    IsTriadSelfRegular H δ p P = IsTriadRegular H δ (triadDensity H P) p P := by rfl

/-- Characterization of `IsTriadSelfRegular H δ p P`. -/
@[simp] theorem isTriadSelfRegular_iff [DecidableEq V] {H : UniformHypergraph 3 V}
    {δ p : ℝ} {P : TriadGraph V} :
    IsTriadSelfRegular H δ p P ↔ IsTriadRegular H δ (triadDensity H P) p P := by rfl

end TriadRegularity

/-! ### 3. Equitable Partitions, Crowded Quintuples, and Reduced Quintuple Systems -/

section EquitablePartitions

variable {V : Type*}

/-- Data of a `(t, ℓ)` vertex-and-pair partition on `V`: exceptional vertex set `V₀`, main
vertex classes `part : Fin t → Finset V`, and bipartite pair graphs
`pairGraph : Fin t → Fin t → Fin ℓ → SimpleGraph V`. -/
structure VertexPairPartition (V : Type*) (t ℓ : ℕ) where
  /-- Exceptional vertex class `V₀`. -/
  V₀ : Finset V
  /-- Main vertex classes `V₁, …, V_t`. -/
  part : Fin t → Finset V
  /-- Bipartite pair graphs `P^{ij}_α` for `i, j : Fin t` and `α : Fin ℓ`. -/
  pairGraph : Fin t → Fin t → Fin ℓ → SimpleGraph V

/-- Predicate stating that `P : VertexPairPartition V t ℓ` is a `(τ, t, ℓ)`-partition on `V`. -/
def IsPairPartition [Fintype V] {t ℓ : ℕ} (τ : ℝ) (P : VertexPairPartition V t ℓ) : Prop :=
  0 < τ ∧ 1 ≤ t ∧ 1 ≤ ℓ ∧
    (∀ i : Fin t, Disjoint P.V₀ (P.part i)) ∧
    Pairwise (fun i j : Fin t ↦ Disjoint (P.part i) (P.part j)) ∧
    (∀ v : V, v ∈ P.V₀ ∨ ∃ i : Fin t, v ∈ P.part i) ∧
    (#P.V₀ : ℝ) ≤ τ * (Fintype.card V : ℝ) ∧
    (∀ i j : Fin t, #(P.part i) = #(P.part j)) ∧
    (∀ (i j : Fin t) (α : Fin ℓ), P.pairGraph i j α = P.pairGraph j i α) ∧
    (∀ i j : Fin t, i ≠ j → ∀ (α : Fin ℓ) (u v : V),
      (P.pairGraph i j α).Adj u v →
        (u ∈ P.part i ∧ v ∈ P.part j) ∨ (u ∈ P.part j ∧ v ∈ P.part i)) ∧
    (∀ i j : Fin t, i ≠ j →
      Pairwise fun α β : Fin ℓ ↦ Disjoint (P.pairGraph i j α) (P.pairGraph i j β)) ∧
    (∀ i j : Fin t, i ≠ j → ∀ x ∈ P.part i, ∀ y ∈ P.part j,
      ∃ α : Fin ℓ, (P.pairGraph i j α).Adj x y)

/-- Definitional unfolding of `IsPairPartition`. -/
theorem isPairPartition_def [Fintype V] {t ℓ : ℕ} (τ : ℝ) (P : VertexPairPartition V t ℓ) :
    IsPairPartition τ P =
      (0 < τ ∧ 1 ≤ t ∧ 1 ≤ ℓ ∧
        (∀ i : Fin t, Disjoint P.V₀ (P.part i)) ∧
        Pairwise (fun i j : Fin t ↦ Disjoint (P.part i) (P.part j)) ∧
        (∀ v : V, v ∈ P.V₀ ∨ ∃ i : Fin t, v ∈ P.part i) ∧
        (#P.V₀ : ℝ) ≤ τ * (Fintype.card V : ℝ) ∧
        (∀ i j : Fin t, #(P.part i) = #(P.part j)) ∧
        (∀ (i j : Fin t) (α : Fin ℓ), P.pairGraph i j α = P.pairGraph j i α) ∧
        (∀ i j : Fin t, i ≠ j → ∀ (α : Fin ℓ) (u v : V),
          (P.pairGraph i j α).Adj u v →
            (u ∈ P.part i ∧ v ∈ P.part j) ∨ (u ∈ P.part j ∧ v ∈ P.part i)) ∧
        (∀ i j : Fin t, i ≠ j →
          Pairwise fun α β : Fin ℓ ↦ Disjoint (P.pairGraph i j α) (P.pairGraph i j β)) ∧
        (∀ i j : Fin t, i ≠ j → ∀ x ∈ P.part i, ∀ y ∈ P.part j,
          ∃ α : Fin ℓ, (P.pairGraph i j α).Adj x y)) := by rfl

/-- Characterization of `IsPairPartition τ P`. -/
@[simp] theorem isPairPartition_iff [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} :
    IsPairPartition τ P ↔
      0 < τ ∧ 1 ≤ t ∧ 1 ≤ ℓ ∧
        (∀ i : Fin t, Disjoint P.V₀ (P.part i)) ∧
        Pairwise (fun i j : Fin t ↦ Disjoint (P.part i) (P.part j)) ∧
        (∀ v : V, v ∈ P.V₀ ∨ ∃ i : Fin t, v ∈ P.part i) ∧
        (#P.V₀ : ℝ) ≤ τ * (Fintype.card V : ℝ) ∧
        (∀ i j : Fin t, #(P.part i) = #(P.part j)) ∧
        (∀ (i j : Fin t) (α : Fin ℓ), P.pairGraph i j α = P.pairGraph j i α) ∧
        (∀ i j : Fin t, i ≠ j → ∀ (α : Fin ℓ) (u v : V),
          (P.pairGraph i j α).Adj u v →
            (u ∈ P.part i ∧ v ∈ P.part j) ∨ (u ∈ P.part j ∧ v ∈ P.part i)) ∧
        (∀ i j : Fin t, i ≠ j →
          Pairwise fun α β : Fin ℓ ↦ Disjoint (P.pairGraph i j α) (P.pairGraph i j β)) ∧
        (∀ i j : Fin t, i ≠ j → ∀ x ∈ P.part i, ∀ y ∈ P.part j,
          ∃ α : Fin ℓ, (P.pairGraph i j α).Adj x y) := by rfl

/-- Monotonicity of `IsPairPartition` in the exceptional-set tolerance `τ`. -/
theorem IsPairPartition.mono_tau [Fintype V] {t ℓ : ℕ} {τ₁ τ₂ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ₁ P) (hτ : τ₁ ≤ τ₂) :
    IsPairPartition τ₂ P := by
  rw [isPairPartition_iff] at hP ⊢
  refine ⟨lt_of_lt_of_le hP.1 hτ, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1, ?_, hP.2.2.2.2.2.2.2⟩
  exact hP.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg _))

/-- Every cross-pair `(x, y) ∈ P.part i × P.part j` (`i ≠ j`) lies in a unique
`P.pairGraph i j α`. -/
theorem IsPairPartition.existsUnique_pairGraph_adj [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) {i j : Fin t} (hij : i ≠ j)
    {x y : V} (hx : x ∈ P.part i) (hy : y ∈ P.part j) :
    ∃! α : Fin ℓ, (P.pairGraph i j α).Adj x y := by
  rw [isPairPartition_iff] at hP
  rcases hP.2.2.2.2.2.2.2.2.2.2.2 i j hij x hx y hy with ⟨α, hα⟩
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  have hdisj := hP.2.2.2.2.2.2.2.2.2.2.1 i j hij (Ne.symm hne)
  have hbot : (⊥ : SimpleGraph V).Adj x y := hdisj.le_bot ⟨hα, hβ⟩
  simp at hbot

/-- Exact vertex-cardinality partition identity `#P.V₀ + ∑ i, #(P.part i) = Fintype.card V`. -/
theorem IsPairPartition.card_V₀_add_sum_card_part [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) :
    #P.V₀ + ∑ i : Fin t, #(P.part i) = Fintype.card V := by
  classical
  rw [isPairPartition_iff] at hP
  have hdisj₀ : Disjoint P.V₀ (Finset.univ.biUnion P.part) := by
    rw [disjoint_biUnion_right]
    intro i _
    exact hP.2.2.2.1 i
  have hunion : P.V₀ ∪ Finset.univ.biUnion P.part = Finset.univ := by
    ext v
    simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]
    exact hP.2.2.2.2.2.1 v
  have hbi : #(Finset.univ.biUnion P.part) = ∑ i : Fin t, #(P.part i) :=
    card_biUnion fun i _ j _ hij ↦ hP.2.2.2.2.1 hij
  rw [← hbi, ← card_union_of_disjoint hdisj₀, hunion, card_univ]

/-- For every `i : Fin t`, `#P.V₀ + t * #(P.part i) = Fintype.card V`. -/
theorem IsPairPartition.card_V₀_add_mul_card_part [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) (i : Fin t) :
    #P.V₀ + t * #(P.part i) = Fintype.card V := by
  rw [← hP.card_V₀_add_sum_card_part]
  congr 1
  have heq : ∀ j : Fin t, #(P.part j) = #(P.part i) :=
    fun j ↦ (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.1 j i
  simp [heq]

/-- For every `i : Fin t`, `t * #(P.part i) ≤ Fintype.card V`. -/
theorem IsPairPartition.mul_card_part_le_card [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) (i : Fin t) :
    t * #(P.part i) ≤ Fintype.card V := by
  have h := hP.card_V₀_add_mul_card_part i
  omega

/-- Lower bound `(1 - τ) * |V| ≤ t * #(P.part i)` for any `i : Fin t`. -/
theorem IsPairPartition.one_sub_tau_mul_card_le [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) (i : Fin t) :
    (1 - τ) * (Fintype.card V : ℝ) ≤ (t : ℝ) * (#(P.part i) : ℝ) := by
  have hcard : (#P.V₀ : ℝ) + (t : ℝ) * (#(P.part i) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hP.card_V₀_add_mul_card_part i
  have hV₀ : (#P.V₀ : ℝ) ≤ τ * (Fintype.card V : ℝ) :=
    (isPairPartition_iff.mp hP).2.2.2.2.2.2.1
  linarith

/-- Predicate stating that `P` is a `(τ, t, ℓ, ε)`-equitable partition on `V`. -/
def IsEquitablePartition [Fintype V] {t ℓ : ℕ} (τ ε : ℝ)
    (P : VertexPairPartition V t ℓ) : Prop :=
  IsPairPartition τ P ∧ 0 < ε ∧
    ∀ i j : Fin t, i ≠ j → ∀ α : Fin ℓ,
      IsBipartiteRegular (P.pairGraph i j α) (P.part i) (P.part j) ε (1 / (ℓ : ℝ))

/-- Definitional unfolding of `IsEquitablePartition`. -/
theorem isEquitablePartition_def [Fintype V] {t ℓ : ℕ} (τ ε : ℝ)
    (P : VertexPairPartition V t ℓ) :
    IsEquitablePartition τ ε P =
      (IsPairPartition τ P ∧ 0 < ε ∧
        ∀ i j : Fin t, i ≠ j → ∀ α : Fin ℓ,
          IsBipartiteRegular (P.pairGraph i j α) (P.part i) (P.part j) ε (1 / (ℓ : ℝ))) := by rfl

/-- Characterization of `IsEquitablePartition τ ε P`. -/
@[simp] theorem isEquitablePartition_iff [Fintype V] {t ℓ : ℕ} {τ ε : ℝ}
    {P : VertexPairPartition V t ℓ} :
    IsEquitablePartition τ ε P ↔
      IsPairPartition τ P ∧ 0 < ε ∧
        ∀ i j : Fin t, i ≠ j → ∀ α : Fin ℓ,
          IsBipartiteRegular (P.pairGraph i j α) (P.part i) (P.part j) ε (1 / (ℓ : ℝ)) := by rfl

/-- Underlying `IsPairPartition` of an `IsEquitablePartition`. -/
theorem IsEquitablePartition.isPairPartition [Fintype V] {t ℓ : ℕ} {τ ε : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P) :
    IsPairPartition τ P := (isEquitablePartition_iff.mp hP).1

/-- Monotonicity of `IsEquitablePartition` in `τ` and `ε`. -/
theorem IsEquitablePartition.mono [Fintype V] {t ℓ : ℕ} {τ₁ τ₂ ε₁ ε₂ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ₁ ε₁ P)
    (hτ : τ₁ ≤ τ₂) (hε : ε₁ ≤ ε₂) :
    IsEquitablePartition τ₂ ε₂ P := by
  rcases isEquitablePartition_iff.mp hP with ⟨hp, hε0, hreg⟩
  exact isEquitablePartition_iff.mpr ⟨hp.mono_tau hτ, lt_of_lt_of_le hε0 hε,
    fun i j hij α ↦ (hreg i j hij α).mono_eps hε⟩

/-- The triad `(P^{ij}_α, P^{jk}_β)` associated to indices `i, j, k : Fin t` and
`α, β : Fin ℓ`. -/
def VertexPairPartition.triadOf {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (i j k : Fin t) (α β : Fin ℓ) : TriadGraph V where
  X := P.part i
  Y := P.part j
  Z := P.part k
  leftGraph := P.pairGraph i j α
  rightGraph := P.pairGraph j k β

/-- Definitional unfolding of `VertexPairPartition.triadOf`. -/
theorem VertexPairPartition.triadOf_def {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (i j k : Fin t) (α β : Fin ℓ) :
    P.triadOf i j k α β =
      ⟨P.part i, P.part j, P.part k, P.pairGraph i j α, P.pairGraph j k β⟩ := by rfl

/-- Left vertex class of `P.triadOf i j k α β`. -/
@[simp] theorem VertexPairPartition.triadOf_X {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (i j k : Fin t) (α β : Fin ℓ) : (P.triadOf i j k α β).X = P.part i := by rfl

/-- Middle vertex class of `P.triadOf i j k α β`. -/
@[simp] theorem VertexPairPartition.triadOf_Y {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (i j k : Fin t) (α β : Fin ℓ) : (P.triadOf i j k α β).Y = P.part j := by rfl

/-- Right vertex class of `P.triadOf i j k α β`. -/
@[simp] theorem VertexPairPartition.triadOf_Z {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (i j k : Fin t) (α β : Fin ℓ) : (P.triadOf i j k α β).Z = P.part k := by rfl

/-- Left graph of `P.triadOf i j k α β`. -/
@[simp] theorem VertexPairPartition.triadOf_leftGraph {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (i j k : Fin t) (α β : Fin ℓ) : (P.triadOf i j k α β).leftGraph = P.pairGraph i j α := by rfl

/-- Right graph of `P.triadOf i j k α β`. -/
@[simp] theorem VertexPairPartition.triadOf_rightGraph {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (i j k : Fin t) (α β : Fin ℓ) : (P.triadOf i j k α β).rightGraph = P.pairGraph j k β := by rfl

/-- For pairwise distinct `i, j, k`, `P.triadOf i j k α β` has pairwise disjoint vertex classes. -/
theorem IsPairPartition.isDisjoint_triadOf [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) {i j k : Fin t}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (α β : Fin ℓ) :
    (P.triadOf i j k α β).IsDisjoint := by
  have hp := (isPairPartition_iff.mp hP).2.2.2.2.1
  exact TriadGraph.isDisjoint_iff.mpr ⟨hp hij, hp hik, hp hjk⟩

/-- Crowded quintuple system `Q_cr(C, p)` of triads with density at least `C * p`. -/
noncomputable def crowdedQuintuples [DecidableEq V] {t ℓ : ℕ} (H : UniformHypergraph 3 V)
    (P : VertexPairPartition V t ℓ) (C p : ℝ) : Finset (Quintuple t ℓ) := by
  classical
  exact Finset.univ.filter fun q ↦
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
      C * p ≤ triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

/-- Membership characterization for `crowdedQuintuples H P C p`. -/
@[simp] theorem mem_crowdedQuintuples_iff [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ} {C p : ℝ}
    {q : Quintuple t ℓ} :
    q ∈ crowdedQuintuples H P C p ↔
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
        C * p ≤ triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  classical
  simp [crowdedQuintuples]

/-- Tuple membership characterization for `crowdedQuintuples H P C p`. -/
theorem mk_mem_crowdedQuintuples_iff [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ} {C p : ℝ}
    {i j k : Fin t} {α β : Fin ℓ} :
    (i, j, k, α, β) ∈ crowdedQuintuples H P C p ↔
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ C * p ≤ triadDensity H (P.triadOf i j k α β) :=
  mem_crowdedQuintuples_iff

/-- `crowdedQuintuples H P C p` is a `(t, ℓ)`-quintuple system. -/
theorem isQuintupleSystem_crowdedQuintuples [DecidableEq V] {t ℓ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ) (C p : ℝ) :
    IsQuintupleSystem (crowdedQuintuples H P C p) := by
  rw [isQuintupleSystem_iff]
  intro q hq
  rcases mem_crowdedQuintuples_iff.mp hq with ⟨h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

/-- Reduced quintuple system `Q(δ, d, p)` of pairwise-distinct triads that have density at least
`d * p` and are `(δ, p)`-regular with respect to `H`. -/
noncomputable def reducedQuintuples [DecidableEq V] {t ℓ : ℕ} (H : UniformHypergraph 3 V)
    (P : VertexPairPartition V t ℓ) (δ d p : ℝ) : Finset (Quintuple t ℓ) := by
  classical
  exact Finset.univ.filter fun q ↦
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
      d * p ≤ triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∧
      IsTriadSelfRegular H δ p (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

/-- Membership characterization for `reducedQuintuples H P δ d p`. -/
@[simp] theorem mem_reducedQuintuples_iff [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ} {δ d p : ℝ}
    {q : Quintuple t ℓ} :
    q ∈ reducedQuintuples H P δ d p ↔
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
        d * p ≤ triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∧
        IsTriadSelfRegular H δ p (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  classical
  simp [reducedQuintuples]

/-- Tuple membership characterization for `reducedQuintuples H P δ d p`. -/
theorem mk_mem_reducedQuintuples_iff [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ} {δ d p : ℝ}
    {i j k : Fin t} {α β : Fin ℓ} :
    (i, j, k, α, β) ∈ reducedQuintuples H P δ d p ↔
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ d * p ≤ triadDensity H (P.triadOf i j k α β) ∧
        IsTriadSelfRegular H δ p (P.triadOf i j k α β) :=
  mem_reducedQuintuples_iff

/-- `reducedQuintuples H P δ d p` is a `(t, ℓ)`-quintuple system. -/
theorem isQuintupleSystem_reducedQuintuples [DecidableEq V] {t ℓ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ) (δ d p : ℝ) :
    IsQuintupleSystem (reducedQuintuples H P δ d p) := by
  rw [isQuintupleSystem_iff]
  intro q hq
  rcases mem_reducedQuintuples_iff.mp hq with ⟨h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

end EquitablePartitions

/-! ### 4. Refinement of Subset Families -/

section Refinements

/-- A family of sets `A` is finer than `B` if every `a ∈ A` is contained in some `b ∈ B`. -/
def IsFinerThan {α : Type*} (A B : Set (Set α)) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, a ⊆ b

/-- Definitional unfolding of `IsFinerThan`. -/
theorem isFinerThan_def {α : Type*} (A B : Set (Set α)) :
    IsFinerThan A B = ∀ a ∈ A, ∃ b ∈ B, a ⊆ b := by rfl

/-- Characterization of `IsFinerThan A B`. -/
@[simp] theorem isFinerThan_iff {α : Type*} {A B : Set (Set α)} :
    IsFinerThan A B ↔ ∀ a ∈ A, ∃ b ∈ B, a ⊆ b := by rfl

/-- Reflexivity of `IsFinerThan`. -/
theorem IsFinerThan.refl {α : Type*} (A : Set (Set α)) : IsFinerThan A A :=
  isFinerThan_iff.mpr fun a ha ↦ ⟨a, ha, Set.Subset.rfl⟩

/-- Transitivity of `IsFinerThan`. -/
theorem IsFinerThan.trans {α : Type*} {A B C : Set (Set α)}
    (hAB : IsFinerThan A B) (hBC : IsFinerThan B C) : IsFinerThan A C := by
  rw [isFinerThan_iff] at hAB hBC ⊢
  intro a ha
  rcases hAB a ha with ⟨b, hb, hab⟩
  rcases hBC b hb with ⟨c, hc, hbc⟩
  exact ⟨c, hc, hab.trans hbc⟩

/-- A family of sets `A` refines `B` if `A` is finer than `B` and `⋃₀ A = ⋃₀ B`. -/
def RefinesFamily {α : Type*} (A B : Set (Set α)) : Prop :=
  IsFinerThan A B ∧ ⋃₀ A = ⋃₀ B

/-- Definitional unfolding of `RefinesFamily`. -/
theorem refinesFamily_def {α : Type*} (A B : Set (Set α)) :
    RefinesFamily A B = (IsFinerThan A B ∧ ⋃₀ A = ⋃₀ B) := by rfl

/-- Characterization of `RefinesFamily A B`. -/
@[simp] theorem refinesFamily_iff {α : Type*} {A B : Set (Set α)} :
    RefinesFamily A B ↔ IsFinerThan A B ∧ ⋃₀ A = ⋃₀ B := by rfl

/-- Reflexivity of `RefinesFamily`. -/
theorem RefinesFamily.refl {α : Type*} (A : Set (Set α)) : RefinesFamily A A :=
  refinesFamily_iff.mpr ⟨IsFinerThan.refl A, rfl⟩

/-- Transitivity of `RefinesFamily`. -/
theorem RefinesFamily.trans {α : Type*} {A B C : Set (Set α)}
    (hAB : RefinesFamily A B) (hBC : RefinesFamily B C) : RefinesFamily A C :=
  refinesFamily_iff.mpr
    ⟨(refinesFamily_iff.mp hAB).1.trans (refinesFamily_iff.mp hBC).1,
      (refinesFamily_iff.mp hAB).2.trans (refinesFamily_iff.mp hBC).2⟩

/-- Family of edge sets `{E(P^{ij}_α) : i ≠ j, α ∈ [ℓ]}` of a `VertexPairPartition`. -/
def VertexPairPartition.pairEdgeFamily {V : Type*} {t ℓ : ℕ} (P : VertexPairPartition V t ℓ) :
    Set (Set (Sym2 V)) :=
  {E | ∃ (i j : Fin t) (α : Fin ℓ), i ≠ j ∧ E = (P.pairGraph i j α).edgeSet}

/-- Membership characterization for `VertexPairPartition.pairEdgeFamily`. -/
@[simp] theorem VertexPairPartition.mem_pairEdgeFamily_iff {V : Type*} {t ℓ : ℕ}
    {P : VertexPairPartition V t ℓ} {E : Set (Sym2 V)} :
    E ∈ P.pairEdgeFamily ↔
      ∃ (i j : Fin t) (α : Fin ℓ), i ≠ j ∧ E = (P.pairGraph i j α).edgeSet := by rfl

end Refinements

end Papers.arxiv_2608_24740
