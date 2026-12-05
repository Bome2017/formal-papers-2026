module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Expander Decomposition with Almost Optimal Overhead

This module defines the fundamental graph-theoretic objects from Section 2 (Preliminaries) of
Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak, *Expander Decomposition with Almost
Optimal Overhead* (`arXiv:2602.15015`):

- Node-weightings `A : V → ℝ` (and integral node-weightings `A : V → ℕ`), subset weight `A(S)`,
  total weight `|A|`, restrictions `A_S`, and degree weightings `deg_G`.
- Multi-commodity demands `Demand V`, `A`-respecting demands, and the `A`-product demand `D_A`.
- Multi-commodity path/walk flows `MulticommodityFlow G D`, edge congestion, and `Routable G D ρ`.
- Cut expansion (`IsCutExpanding`, `IsCutExpander`, bridged to `SimpleGraph.conductance`) and
  flow expansion (`IsFlowExpanding`, `IsFlowExpander`).
- Nonnegative edge lengths `EdgeLength G`, shortest-path distances `weightedDist G ℓ u v`,
  metric balls `ball G ℓ x r`, and cut boundaries `cutEdges G S`, `cutSize G S`.

## Main definitions

- `Papers.arxiv_2602_15015.Demand`: symmetric nonnegative off-diagonal demand on pairs of
  vertices.
- `Papers.arxiv_2602_15015.productDemand`: the `A`-product demand `D_A(u, v) = A(u) A(v) / |A|`.
- `Papers.arxiv_2602_15015.MulticommodityFlow`, `Papers.arxiv_2602_15015.Routable`:
  feasible fractional multi-commodity routing and congestion bound.
- `Papers.arxiv_2602_15015.IsCutExpanding`, `Papers.arxiv_2602_15015.IsFlowExpanding`,
  `Papers.arxiv_2602_15015.IsCutExpander`, `Papers.arxiv_2602_15015.IsFlowExpander`.
- `Papers.arxiv_2602_15015.EdgeLength`, `Papers.arxiv_2602_15015.weightedDist`,
  `Papers.arxiv_2602_15015.ball`.
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

/-! ### Unordered-pair sums and graph cuts -/

section GraphCuts

variable {V : Type*}

/-- Sum of a symmetric off-diagonal function `f : V → V → ℝ` over unordered pairs `{u, v}`.
Defined as half the full double sum; equals the sum over non-diagonal elements of `Sym2 V`. -/
noncomputable def unorderedPairSum [Fintype V] (f : V → V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, f u v) / 2

/-- Explicit formula for `unorderedPairSum` as half the double sum. -/
theorem unorderedPairSum_eq_half_sum [Fintype V] (f : V → V → ℝ) :
    unorderedPairSum f = (∑ u : V, ∑ v : V, f u v) / 2 := by
  unfold unorderedPairSum; rfl

/-- Sum of a function over a finset of vertices `S` and a finset `T`. -/
def crossSum (f : V → V → ℝ) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, f u v

/-- Explicit sum formula for `crossSum`. -/
theorem crossSum_eq_sum (f : V → V → ℝ) (S T : Finset V) :
    crossSum f S T = ∑ u ∈ S, ∑ v ∈ T, f u v := by
  unfold crossSum; rfl

theorem unorderedPairSum_nonneg [Fintype V] {f : V → V → ℝ} (hf : ∀ u v, 0 ≤ f u v) :
    0 ≤ unorderedPairSum f := by
  unfold unorderedPairSum
  exact div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hf u v) (by norm_num)

theorem unorderedPairSum_le_unorderedPairSum [Fintype V] {f g : V → V → ℝ}
    (h : ∀ u v, f u v ≤ g u v) :
    unorderedPairSum f ≤ unorderedPairSum g := by
  unfold unorderedPairSum
  gcongr with u _ v _
  exact h u v

theorem unorderedPairSum_add [Fintype V] (f g : V → V → ℝ) :
    unorderedPairSum (fun u v => f u v + g u v) = unorderedPairSum f + unorderedPairSum g := by
  unfold unorderedPairSum
  simp only [Finset.sum_add_distrib, add_div]

theorem unorderedPairSum_const_mul [Fintype V] (c : ℝ) (f : V → V → ℝ) :
    unorderedPairSum (fun u v => c * f u v) = c * unorderedPairSum f := by
  unfold unorderedPairSum
  simp only [← Finset.mul_sum, mul_div_assoc]

theorem unorderedPairSum_eq_sum_sym2 [Fintype V] [DecidableEq V] {f : V → V → ℝ}
    (hsym : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0) :
    unorderedPairSum f =
      ∑ p ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag), Sym2.lift ⟨f, hsym⟩ p := by
  unfold unorderedPairSum
  have h2 :
      2 * ∑ p ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag), Sym2.lift ⟨f, hsym⟩ p =
        ∑ u : V, ∑ v : V, f u v := by
    have hprod :
        ∑ u : V, ∑ v : V, f u v =
          ∑ x ∈ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2), f x.1 x.2 := by
      rw [← Finset.sum_product']
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      rw [hx, hdiag]
    rw [hprod]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2))
      (t := Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag))
      (g := fun x : V × V => s(x.1, x.2))
      (f := fun x : V × V => f x.1 x.2)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact Sym2.mk_isDiag_iff.not.mpr hx)
    rw [← hfib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hp
      have hset :
          Finset.filter (fun x : V × V => s(x.1, x.2) = s(a, b))
              (Finset.filter (fun p : V × V => p.1 ≠ p.2) Finset.univ) =
            {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hxy⟩
          exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1)]
      simp only [Sym2.lift_mk, hsym b a]
      ring
  linarith

/-- The finset of undirected edges `δ_G(S) = E(S, V \ S)` crossing a cut `S` in `G`. -/
def cutEdges [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  (G.interedges S Sᶜ).image fun e => s(e.1, e.2)

/-- The number `|δ_G(S)|` of undirected edges crossing the cut `(S, V \ S)`. -/
def cutSize [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  #(G.interedges S Sᶜ)

/-- Formula for `cutSize` via `SimpleGraph.interedges`. -/
theorem cutSize_eq_card_interedges [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) :
    cutSize G S = #(G.interedges S Sᶜ) := by
  unfold cutSize; rfl

theorem card_cutEdges_eq_cutSize [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) : #(cutEdges G S) = cutSize G S := by
  unfold cutEdges cutSize
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hx hy
  rw [Sym2.eq_iff] at hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ hx.1) hy.2.1

theorem mem_cutEdges_iff [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (u v : V) :
    s(u, v) ∈ cutEdges G S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  unfold cutEdges
  simp only [Finset.mem_image, SimpleGraph.mem_interedges_iff, Finset.mem_compl, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hadj⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨hadj.symm, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨(u, v), ⟨hu, hv, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), ⟨hv, hu, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem cutEdges_subset_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) : cutEdges G S ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cutEdges_iff] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact he.1

theorem cutSize_compl [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : cutSize G Sᶜ = cutSize G S := by
  unfold cutSize
  rw [compl_compl]
  apply Finset.card_bij (fun e _ => e.swap)
  · intro e he
    rw [SimpleGraph.mem_interedges_iff] at he ⊢
    exact ⟨he.2.1, he.1, he.2.2.symm⟩
  · intro _ _ _ _ h
    exact Prod.swap_injective h
  · intro e he
    refine ⟨e.swap, ?_, Prod.swap_swap e⟩
    rw [SimpleGraph.mem_interedges_iff] at he ⊢
    exact ⟨he.2.1, he.1, he.2.2.symm⟩

@[simp]
theorem cutSize_empty [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    cutSize G ∅ = 0 := by
  unfold cutSize
  simp

@[simp]
theorem cutSize_univ [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    cutSize G Finset.univ = 0 := by
  rw [← compl_empty, cutSize_compl, cutSize_empty]

end GraphCuts

/-! ### Node-weightings -/

section NodeWeight

variable {V : Type*}

/-- Subset mass `A(S) = ∑ v ∈ S, A v` of a real-valued node-weighting `A : V → ℝ`. -/
def nodeWeightSum (A : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, A v

/-- Explicit sum formula for `nodeWeightSum`. -/
theorem nodeWeightSum_eq_sum (A : V → ℝ) (S : Finset V) :
    nodeWeightSum A S = ∑ v ∈ S, A v := by
  unfold nodeWeightSum; rfl

/-- Total mass `|A| = A(V)` of a real-valued node-weighting `A : V → ℝ`. -/
def totalWeight [Fintype V] (A : V → ℝ) : ℝ :=
  ∑ v : V, A v

/-- Explicit sum formula for `totalWeight`. -/
theorem totalWeight_eq_sum [Fintype V] (A : V → ℝ) :
    totalWeight A = ∑ v : V, A v := by
  unfold totalWeight; rfl

/-- Single-vertex bound `A v ≤ totalWeight A` for nonnegative `A`. -/
theorem apply_le_totalWeight [Fintype V] {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) (v : V) :
    A v ≤ totalWeight A :=
  Finset.single_le_sum (f := A) (fun w _ => hA w) (Finset.mem_univ v)

/-- Support `supp(A) = {v ∈ V | A v > 0}` of a node-weighting `A : V → ℝ`. -/
noncomputable def weightSupport [Fintype V] (A : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => 0 < A v

/-- Restriction `A_S` of a node-weighting `A` to a subset `S ⊆ V`. -/
def restrictWeight [DecidableEq V] (A : V → ℝ) (S : Finset V) : V → ℝ :=
  fun v => if v ∈ S then A v else 0

/-- Evaluation of `restrictWeight` at a vertex. -/
theorem restrictWeight_apply [DecidableEq V] (A : V → ℝ) (S : Finset V) (v : V) :
    restrictWeight A S v = if v ∈ S then A v else 0 := by
  unfold restrictWeight; rfl

/-- Natural-valued degree weighting `deg_G(v)` cast to `ℝ`. -/
def degWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  fun v => (G.degree v : ℝ)

/-- Evaluation of `degWeight` at a vertex. -/
theorem degWeight_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degWeight G v = (G.degree v : ℝ) := by
  unfold degWeight; rfl

/-- Real-valued cast of an integral node-weighting `A : V → ℕ`. -/
def natWeight (A : V → ℕ) : V → ℝ :=
  fun v => (A v : ℝ)

/-- Evaluation of `natWeight` at a vertex. -/
theorem natWeight_apply (A : V → ℕ) (v : V) : natWeight A v = (A v : ℝ) := by
  unfold natWeight; rfl

/-- Nonnegativity of `natWeight`. -/
theorem natWeight_nonneg (A : V → ℕ) (v : V) : 0 ≤ natWeight A v :=
  Nat.cast_nonneg (A v)

theorem nodeWeightSum_nonneg {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) (S : Finset V) :
    0 ≤ nodeWeightSum A S :=
  Finset.sum_nonneg fun v _ => hA v

theorem totalWeight_nonneg [Fintype V] {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) :
    0 ≤ totalWeight A :=
  Finset.sum_nonneg fun v _ => hA v

theorem nodeWeightSum_mono {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) {S T : Finset V} (hST : S ⊆ T) :
    nodeWeightSum A S ≤ nodeWeightSum A T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ => hA v

theorem nodeWeightSum_le_totalWeight [Fintype V] {A : V → ℝ} (hA : ∀ v, 0 ≤ A v)
    (S : Finset V) : nodeWeightSum A S ≤ totalWeight A :=
  nodeWeightSum_mono hA (Finset.subset_univ S)

theorem nodeWeightSum_add_compl [Fintype V] [DecidableEq V] (A : V → ℝ) (S : Finset V) :
    nodeWeightSum A S + nodeWeightSum A Sᶜ = totalWeight A := by
  unfold nodeWeightSum totalWeight
  exact Finset.sum_add_sum_compl S A

theorem totalWeight_restrictWeight [Fintype V] [DecidableEq V] (A : V → ℝ) (S : Finset V) :
    totalWeight (restrictWeight A S) = nodeWeightSum A S := by
  unfold totalWeight restrictWeight nodeWeightSum
  simp

theorem nodeWeightSum_degWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : nodeWeightSum (degWeight G) S = (G.vol S : ℝ) := by
  unfold nodeWeightSum degWeight SimpleGraph.vol
  exact (Nat.cast_sum S (fun v => G.degree v)).symm

theorem totalWeight_degWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalWeight (degWeight G) = (G.totalVol : ℝ) := by
  unfold totalWeight degWeight SimpleGraph.totalVol SimpleGraph.vol
  exact (Nat.cast_sum Finset.univ (fun v => G.degree v)).symm

theorem totalWeight_degWeight_eq_two_mul_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : totalWeight (degWeight G) = 2 * (#G.edgeFinset : ℝ) := by
  rw [totalWeight_degWeight, G.totalVol_eq_two_mul_card_edgeFinset]
  push_cast
  ring

theorem mem_weightSupport_iff [Fintype V] {A : V → ℝ} {v : V} :
    v ∈ weightSupport A ↔ 0 < A v := by
  classical
  simp [weightSupport]

theorem nodeWeightSum_weightSupport [Fintype V] {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) :
    nodeWeightSum A (weightSupport A) = totalWeight A := by
  classical
  unfold nodeWeightSum totalWeight weightSupport
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v _ hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
  exact le_antisymm hv (hA v)

end NodeWeight

/-! ### Multi-commodity demands and product demand -/

/-- A multi-commodity demand `D` on unordered pairs of vertices in `V`: nonnegative, symmetric,
and vanishing on the diagonal. -/
@[ext]
structure Demand (V : Type*) where
  /-- Amount of flow requested between `u` and `v`. -/
  val : V → V → ℝ
  /-- Pair demands are nonnegative. -/
  nonneg : ∀ u v, 0 ≤ val u v
  /-- Demands are symmetric (`D(u, v) = D(v, u)`). -/
  symm : ∀ u v, val u v = val v u
  /-- Self-demands vanish (`D(u, u) = 0`). -/
  diag_zero : ∀ u, val u u = 0

namespace Demand

variable {V : Type*}

/-- Zero demand. -/
def zero : Demand V where
  val _ _ := 0
  nonneg _ _ := le_rfl
  symm _ _ := rfl
  diag_zero _ := rfl

@[simp]
theorem zero_val (u v : V) : (zero : Demand V).val u v = 0 := by
  unfold zero; rfl

instance : Inhabited (Demand V) := ⟨zero⟩

/-- A demand `D` respects node-weighting `A` if `∑_{y ≠ x} D(x, y) ≤ A(x)` for all `x`. -/
def Respects [Fintype V] (D : Demand V) (A : V → ℝ) : Prop :=
  ∀ x : V, ∑ y : V, D.val x y ≤ A x

/-- Characterization of `Demand.Respects`. -/
theorem respects_iff [Fintype V] (D : Demand V) (A : V → ℝ) :
    D.Respects A ↔ ∀ x : V, ∑ y : V, D.val x y ≤ A x := by
  unfold Respects; rfl

theorem respects_iff_sum_erase [Fintype V] [DecidableEq V] (D : Demand V) (A : V → ℝ) :
    D.Respects A ↔ ∀ x : V, ∑ y ∈ Finset.univ.erase x, D.val x y ≤ A x := by
  unfold Respects
  refine forall_congr' fun x => ?_
  have h := Finset.add_sum_erase Finset.univ (fun y => D.val x y) (Finset.mem_univ x)
  rw [D.diag_zero x, zero_add] at h
  rw [h]

/-- Total demand crossing between two subsets `S` and `T`: `D(S, T) = ∑_{s ∈ S, t ∈ T} D(s, t)`. -/
def cutDemand (D : Demand V) (S T : Finset V) : ℝ :=
  ∑ s ∈ S, ∑ t ∈ T, D.val s t

/-- Explicit sum formula for `Demand.cutDemand`. -/
theorem cutDemand_eq_sum (D : Demand V) (S T : Finset V) :
    D.cutDemand S T = ∑ s ∈ S, ∑ t ∈ T, D.val s t := by
  unfold cutDemand; rfl

theorem cutDemand_nonneg (D : Demand V) (S T : Finset V) : 0 ≤ D.cutDemand S T :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => D.nonneg s t

theorem cutDemand_comm (D : Demand V) (S T : Finset V) :
    D.cutDemand S T = D.cutDemand T S := by
  unfold cutDemand
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => D.symm s t

theorem cutDemand_le_left [Fintype V] {D : Demand V} {A : V → ℝ}
    (hD : D.Respects A) (S T : Finset V) :
    D.cutDemand S T ≤ nodeWeightSum A S := by
  unfold cutDemand nodeWeightSum
  apply Finset.sum_le_sum
  intro s _
  calc ∑ t ∈ T, D.val s t
      ≤ ∑ t : V, D.val s t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun t _ _ => D.nonneg s t
    _ ≤ A s := hD s

theorem cutDemand_le_min [Fintype V] [DecidableEq V] {D : Demand V} {A : V → ℝ}
    (hD : D.Respects A) (S : Finset V) :
    D.cutDemand S Sᶜ ≤ min (nodeWeightSum A S) (nodeWeightSum A Sᶜ) := by
  refine le_min (cutDemand_le_left hD S Sᶜ) ?_
  rw [cutDemand_comm]
  exact cutDemand_le_left hD Sᶜ S

theorem unorderedPairSum_le_half_totalWeight [Fintype V] {D : Demand V} {A : V → ℝ}
    (hD : D.Respects A) :
    unorderedPairSum D.val ≤ totalWeight A / 2 := by
  unfold unorderedPairSum totalWeight
  gcongr with u _
  exact hD u

end Demand

/-- The `A`-product demand `D_A(u, v) = A(u) * A(v) / |A|` for `u ≠ v` and `0` on the diagonal. -/
noncomputable def productDemand {V : Type*} [Fintype V] (A : V → ℝ)
    (hA : ∀ v, 0 ≤ A v) : Demand V where
  val u v := by
    classical
    exact if u = v then 0 else A u * A v / totalWeight A
  nonneg u v := by
    classical
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hA u) (hA v)) (totalWeight_nonneg hA)
  symm u v := by
    classical
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', mul_comm]
  diag_zero u := by
    classical
    simp

theorem productDemand_val_of_ne {V : Type*} [Fintype V] {A : V → ℝ} (hA : ∀ v, 0 ≤ A v)
    {u v : V} (huv : u ≠ v) :
    (productDemand A hA).val u v = A u * A v / totalWeight A := by
  classical
  simp [productDemand, huv]

theorem productDemand_respects {V : Type*} [Fintype V] {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) :
    (productDemand A hA).Respects A := by
  classical
  intro x
  by_cases htot : totalWeight A = 0
  · have hzero : ∀ v, A v = 0 := fun v => by
      have hle : A v ≤ totalWeight A :=
        Finset.single_le_sum (f := A) (fun w _ => hA w) (Finset.mem_univ v)
      linarith [hA v]
    have hsum : ∑ y : V, (productDemand A hA).val x y = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases hxy : x = y
      · simp [productDemand, hxy]
      · simp [productDemand, hxy, hzero x]
    rw [hsum]
    exact hA x
  · have hpos : 0 < totalWeight A := lt_of_le_of_ne (totalWeight_nonneg hA) (Ne.symm htot)
    calc ∑ y : V, (productDemand A hA).val x y
        ≤ ∑ y : V, A x * A y / totalWeight A := by
          apply Finset.sum_le_sum
          intro y _
          by_cases hxy : x = y
          · simp only [productDemand, hxy, ↓reduceIte]
            exact div_nonneg (mul_nonneg (hA y) (hA y)) hpos.le
          · simp [productDemand, hxy]
      _ = (A x * ∑ y : V, A y) / totalWeight A := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = A x := by
          unfold totalWeight at hpos ⊢
          exact mul_div_cancel_right₀ (A x) hpos.ne'

theorem productDemand_cutDemand_of_disjoint {V : Type*} [Fintype V] {A : V → ℝ}
    (hA : ∀ v, 0 ≤ A v) {S T : Finset V} (hST : Disjoint S T) :
    (productDemand A hA).cutDemand S T =
      nodeWeightSum A S * nodeWeightSum A T / totalWeight A := by
  unfold Demand.cutDemand nodeWeightSum
  have hterm : ∀ s ∈ S, ∑ t ∈ T, (productDemand A hA).val s t =
      (A s * ∑ t ∈ T, A t) / totalWeight A := by
    intro s hs
    have hne : ∀ t ∈ T, s ≠ t := fun t ht hst =>
      Finset.disjoint_left.mp hST hs (hst ▸ ht)
    calc ∑ t ∈ T, (productDemand A hA).val s t
        = ∑ t ∈ T, A s * A t / totalWeight A :=
          Finset.sum_congr rfl fun t ht => productDemand_val_of_ne hA (hne t ht)
      _ = (A s * ∑ t ∈ T, A t) / totalWeight A := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul]

/-! ### Multi-commodity flows, routability, and expansion -/

section FlowAndExpansion

variable {V : Type*}

/-- A single weighted route in a multi-commodity flow: a walk in `G` between `src` and `dst`
carrying nonnegative flow `amount`. -/
structure FlowRoute (G : SimpleGraph V) where
  /-- Starting vertex of the walk. -/
  src : V
  /-- Ending vertex of the walk. -/
  dst : V
  /-- Graph walk along which flow is sent. -/
  walk : G.Walk src dst
  /-- Nonnegative flow value carried by this walk. -/
  amount : ℝ
  /-- Flow amounts are nonnegative. -/
  amount_nonneg : 0 ≤ amount

/-- A feasible multi-commodity flow routing demand `D` in an undirected graph `G`. -/
structure MulticommodityFlow (G : SimpleGraph V) (D : Demand V) where
  /-- Finite list of weighted walks forming the flow decomposition. -/
  routes : List (FlowRoute G)
  /-- For every unordered pair `{u, v}` with `u ≠ v`, the total flow routed between `u` and `v`
  equals `D(u, v)`. -/
  routes_demand : ∀ u v : V, u ≠ v →
    (routes.map fun r => by
      classical
      exact if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum = D.val u v

/-- Total flow load sent along an undirected edge `e : Sym2 V` by a multi-commodity flow `F`. -/
noncomputable def MulticommodityFlow.edgeLoad {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (e : Sym2 V) : ℝ := by
  classical
  exact (F.routes.map fun r => r.amount * (r.walk.edges.count e : ℝ)).sum

/-- Explicit sum formula for `MulticommodityFlow.edgeLoad`. -/
theorem MulticommodityFlow.edgeLoad_eq_sum [DecidableEq V] {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (e : Sym2 V) :
    F.edgeLoad e = (F.routes.map fun r => r.amount * (r.walk.edges.count e : ℝ)).sum := by
  unfold MulticommodityFlow.edgeLoad
  congr 1
  apply List.map_congr_left
  intro r _
  congr 2
  convert rfl

theorem MulticommodityFlow.edgeLoad_nonneg {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (e : Sym2 V) : 0 ≤ F.edgeLoad e := by
  classical
  unfold MulticommodityFlow.edgeLoad
  exact List.sum_nonneg (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact mul_nonneg r.amount_nonneg (Nat.cast_nonneg _))

theorem MulticommodityFlow.edgeLoad_eq_zero_of_notMem {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) {e : Sym2 V} (he : e ∉ G.edgeSet) :
    F.edgeLoad e = 0 := by
  classical
  unfold MulticommodityFlow.edgeLoad
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
  have hnotmem : e ∉ r.walk.edges := fun hm =>
    he (r.walk.edges_subset_edgeSet hm)
  rw [List.count_eq_zero.mpr hnotmem]
  simp

/-- A demand `D` is routable in `G` with congestion at most `ρ` if there exists a feasible
multi-commodity flow whose load on every edge is at most `ρ`. -/
def Routable (G : SimpleGraph V) (D : Demand V) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∃ F : MulticommodityFlow G D, ∀ e : Sym2 V, F.edgeLoad e ≤ ρ

/-- Characterization of `Routable`. -/
theorem routable_iff (G : SimpleGraph V) (D : Demand V) (ρ : ℝ) :
    Routable G D ρ ↔ 0 ≤ ρ ∧ ∃ F : MulticommodityFlow G D, ∀ e : Sym2 V, F.edgeLoad e ≤ ρ := by
  unfold Routable; rfl

theorem Routable.mono {G : SimpleGraph V} {D : Demand V} {ρ₁ ρ₂ : ℝ}
    (h : Routable G D ρ₁) (hρ : ρ₁ ≤ ρ₂) : Routable G D ρ₂ := by
  rcases h with ⟨hρ₁, F, hF⟩
  exact ⟨hρ₁.trans hρ, F, fun e => (hF e).trans hρ⟩

theorem Routable.of_le {G H : SimpleGraph V} (hGH : G ≤ H) {D : Demand V} {ρ : ℝ}
    (h : Routable G D ρ) : Routable H D ρ := by
  classical
  rcases h with ⟨hρ, F, hF⟩
  refine ⟨hρ, ⟨F.routes.map fun r =>
    ⟨r.src, r.dst, r.walk.mapLe hGH, r.amount, r.amount_nonneg⟩, ?_⟩, ?_⟩
  · intro u v huv
    rw [List.map_map]
    exact F.routes_demand u v huv
  · intro e
    unfold MulticommodityFlow.edgeLoad
    rw [List.map_map]
    have hEq :
        ((fun r : FlowRoute H => r.amount * (r.walk.edges.count e : ℝ)) ∘
          fun r : FlowRoute G =>
            (⟨r.src, r.dst, r.walk.mapLe hGH, r.amount, r.amount_nonneg⟩ : FlowRoute H)) =
          fun r : FlowRoute G => r.amount * (r.walk.edges.count e : ℝ) := by
      funext r
      simp
    rw [hEq]
    exact hF e

theorem routable_zero_demand (G : SimpleGraph V) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Routable G Demand.zero ρ := by
  refine ⟨hρ, ⟨[], ?_⟩, ?_⟩
  · intro u v _; rfl
  · intro e
    simpa [MulticommodityFlow.edgeLoad] using hρ

variable [Fintype V]

/-- A node-weighting `A` is `φ`-cut-expanding in `G` if for every nonempty proper subset
`S ⊆ V`, `|δ_G(S)| ≥ φ * min(A(S), A(V \ S))`. -/
def IsCutExpanding (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (A : V → ℝ) (φ : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    φ * min (nodeWeightSum A S) (nodeWeightSum A Sᶜ) ≤ (cutSize G S : ℝ)

/-- Characterization of `IsCutExpanding`. -/
theorem isCutExpanding_iff (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (A : V → ℝ) (φ : ℝ) :
    IsCutExpanding G A φ ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        φ * min (nodeWeightSum A S) (nodeWeightSum A Sᶜ) ≤ (cutSize G S : ℝ) := by
  unfold IsCutExpanding; rfl

/-- A node-weighting `A` is `φ`-flow-expanding in `G` if every `A`-respecting demand is
routable in `G` with congestion at most `1 / φ`. -/
def IsFlowExpanding (G : SimpleGraph V) (A : V → ℝ) (φ : ℝ) : Prop :=
  ∀ D : Demand V, D.Respects A → Routable G D (1 / φ)

/-- Characterization of `IsFlowExpanding`. -/
theorem isFlowExpanding_iff (G : SimpleGraph V) (A : V → ℝ) (φ : ℝ) :
    IsFlowExpanding G A φ ↔ ∀ D : Demand V, D.Respects A → Routable G D (1 / φ) := by
  unfold IsFlowExpanding; rfl

/-- `G` is a `φ`-cut-expander if `deg_G` is `φ`-cut-expanding in `G`. -/
def IsCutExpander (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (φ : ℝ) : Prop :=
  IsCutExpanding G (degWeight G) φ

/-- Characterization of `IsCutExpander`. -/
theorem isCutExpander_iff (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (φ : ℝ) :
    IsCutExpander G φ ↔ IsCutExpanding G (degWeight G) φ := by
  unfold IsCutExpander; rfl

/-- `G` is a `φ`-flow-expander if `deg_G` is `φ`-flow-expanding in `G`. -/
def IsFlowExpander (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ) : Prop :=
  IsFlowExpanding G (degWeight G) φ

/-- Characterization of `IsFlowExpander`. -/
theorem isFlowExpander_iff (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ) :
    IsFlowExpander G φ ↔ IsFlowExpanding G (degWeight G) φ := by
  unfold IsFlowExpander; rfl

theorem isCutExpander_iff_le_conductance (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (φ : ℝ) :
    IsCutExpander G φ ↔ φ ≤ G.conductance := by
  rw [G.le_conductance_iff hG]
  unfold IsCutExpander IsCutExpanding cutSize
  constructor
  · intro h S hvol hhalf
    have hne : S.Nonempty := by
      by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty.mp h', G.vol_empty] at hvol
      exact lt_irrefl 0 hvol
    have hnu : S ≠ Finset.univ := by
      intro h'
      subst h'
      have htot : G.totalVol = G.vol Finset.univ := rfl
      have hpos : 0 < G.totalVol := htot ▸ hvol
      omega
    have hcut := h S hne hnu
    rw [nodeWeightSum_degWeight, nodeWeightSum_degWeight] at hcut
    have hle : G.vol S ≤ G.vol Sᶜ := by
      have := G.vol_add_vol_compl S
      omega
    rw [min_eq_left (Nat.cast_le.mpr hle)] at hcut
    exact hcut
  · intro h S _ _
    rw [nodeWeightSum_degWeight, nodeWeightSum_degWeight]
    by_cases hle : G.vol S ≤ G.vol Sᶜ
    · rw [min_eq_left (Nat.cast_le.mpr hle)]
      by_cases hvol : 0 < G.vol S
      · have hhalf : 2 * G.vol S ≤ G.totalVol := by
          have := G.vol_add_vol_compl S; omega
        exact h S hvol hhalf
      · have hv0 : G.vol S = 0 := Nat.eq_zero_of_not_pos hvol
        simp [hv0]
    · push Not at hle
      rw [min_eq_right (Nat.cast_le.mpr hle.le)]
      by_cases hvol : 0 < G.vol Sᶜ
      · have hhalf : 2 * G.vol Sᶜ ≤ G.totalVol := by
          have := G.vol_add_vol_compl S; omega
        have h' := h Sᶜ hvol hhalf
        have hswap : #(G.interedges Sᶜ Sᶜᶜ) = #(G.interedges S Sᶜ) := by
          simpa [cutSize] using cutSize_compl G S
        rwa [hswap] at h'
      · have hv0 : G.vol Sᶜ = 0 := Nat.eq_zero_of_not_pos hvol
        simp [hv0]

theorem IsFlowExpanding.mono_weight {G : SimpleGraph V} {A B : V → ℝ} {φ : ℝ}
    (hB : IsFlowExpanding G B φ) (hAB : ∀ v, A v ≤ B v) :
    IsFlowExpanding G A φ := by
  intro D hD
  exact hB D fun x => (hD x).trans (hAB x)

theorem IsFlowExpanding.mono_phi {G : SimpleGraph V} {A : V → ℝ} {φ₁ φ₂ : ℝ}
    (h : IsFlowExpanding G A φ₂) (hφ₁ : 0 < φ₁) (h12 : φ₁ ≤ φ₂) :
    IsFlowExpanding G A φ₁ := by
  intro D hD
  exact (h D hD).mono (one_div_le_one_div_of_le hφ₁ h12)

end FlowAndExpansion

/-! ### Edge lengths, weighted shortest-path distances, and metric balls -/

section WeightedMetric

variable {V : Type*}

/-- Nonnegative edge-length assignment `ℓ : Sym2 V → ℝ` on a graph `G`. -/
@[ext]
structure EdgeLength (G : SimpleGraph V) where
  /-- Length assigned to each unordered pair (edge). -/
  len : Sym2 V → ℝ
  /-- Edge lengths are nonnegative. -/
  nonneg : ∀ e, 0 ≤ len e

/-- Total edge length `∑_{e ∈ E(G)} ℓ_e` on a finite graph `G`. -/
def EdgeLength.totalLength [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ℓ : EdgeLength G) : ℝ :=
  ∑ e ∈ G.edgeFinset, ℓ.len e

/-- Explicit sum formula for `EdgeLength.totalLength`. -/
theorem EdgeLength.totalLength_eq_sum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ℓ : EdgeLength G) :
    ℓ.totalLength = ∑ e ∈ G.edgeFinset, ℓ.len e := by
  unfold EdgeLength.totalLength; rfl

theorem EdgeLength.totalLength_nonneg [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ℓ : EdgeLength G) :
    0 ≤ ℓ.totalLength :=
  Finset.sum_nonneg fun e _ => ℓ.nonneg e

/-- Weighted length `∑_{e ∈ p.edges} ℓ_e` of a graph walk `p` in `G`. -/
def weightedWalkLen {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (p : G.Walk u v) : ℝ :=
  (p.edges.map ℓ.len).sum

/-- Explicit list-sum formula for `weightedWalkLen`. -/
theorem weightedWalkLen_eq_sum {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (p : G.Walk u v) :
    weightedWalkLen ℓ p = (p.edges.map ℓ.len).sum := by
  unfold weightedWalkLen; rfl

theorem weightedWalkLen_nonneg {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (p : G.Walk u v) : 0 ≤ weightedWalkLen ℓ p :=
  List.sum_nonneg (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact ℓ.nonneg e)

@[simp]
theorem weightedWalkLen_nil {G : SimpleGraph V} (ℓ : EdgeLength G) (u : V) :
    weightedWalkLen ℓ (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  simp [weightedWalkLen]

@[simp]
theorem weightedWalkLen_cons {G : SimpleGraph V} (ℓ : EdgeLength G) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    weightedWalkLen ℓ (SimpleGraph.Walk.cons h p) = ℓ.len s(u, v) + weightedWalkLen ℓ p := by
  simp [weightedWalkLen]

@[simp]
theorem weightedWalkLen_append {G : SimpleGraph V} (ℓ : EdgeLength G) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    weightedWalkLen ℓ (p.append q) = weightedWalkLen ℓ p + weightedWalkLen ℓ q := by
  unfold weightedWalkLen
  rw [SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

@[simp]
theorem weightedWalkLen_reverse {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (p : G.Walk u v) :
    weightedWalkLen ℓ p.reverse = weightedWalkLen ℓ p := by
  unfold weightedWalkLen
  rw [SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

theorem weightedWalkLen_bypass_le [DecidableEq V] {G : SimpleGraph V} (ℓ : EdgeLength G)
    {u v : V} (p : G.Walk u v) :
    weightedWalkLen ℓ p.bypass ≤ weightedWalkLen ℓ p := by
  unfold weightedWalkLen
  have hsub : p.bypass.edges.Sublist p.edges := by
    induction p with
    | nil => exact List.Sublist.refl _
    | @cons u v w h q ih =>
      simp only [SimpleGraph.Walk.bypass]
      split_ifs with hu
      · have hdrop : (q.bypass.dropUntil u hu).edges.Sublist q.bypass.edges := by
          have heq := congrArg SimpleGraph.Walk.edges (SimpleGraph.Walk.take_spec q.bypass hu)
          rw [SimpleGraph.Walk.edges_append] at heq
          rw [← heq]
          exact List.sublist_append_right _ _
        exact hdrop.trans (ih.trans (List.sublist_cons_self _ _))
      · exact List.Sublist.cons_cons _ ih
  exact (hsub.map ℓ.len).sum_le_sum (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact ℓ.nonneg e)

/-- Shortest-path distance `dist_ℓ(u, v) ∈ ℝ≥0∞` in `G` under edge lengths `ℓ`.
Equals `⊤` when `u` and `v` are in different connected components. -/
noncomputable def weightedDist (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) : ENNReal :=
  ⨅ p : G.Walk u v, ENNReal.ofReal (weightedWalkLen ℓ p)

/-- Infimum characterization of `weightedDist`. -/
theorem weightedDist_eq_iInf (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) :
    weightedDist G ℓ u v = ⨅ p : G.Walk u v, ENNReal.ofReal (weightedWalkLen ℓ p) := by
  unfold weightedDist; rfl

theorem weightedDist_le_of_walk {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (p : G.Walk u v) :
    weightedDist G ℓ u v ≤ ENNReal.ofReal (weightedWalkLen ℓ p) :=
  iInf_le _ p

@[simp]
theorem weightedDist_self (G : SimpleGraph V) (ℓ : EdgeLength G) (u : V) :
    weightedDist G ℓ u u = 0 := by
  apply le_antisymm _ bot_le
  calc weightedDist G ℓ u u
      ≤ ENNReal.ofReal (weightedWalkLen ℓ SimpleGraph.Walk.nil) :=
        weightedDist_le_of_walk ℓ SimpleGraph.Walk.nil
    _ = 0 := by simp

theorem weightedDist_comm (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) :
    weightedDist G ℓ u v = weightedDist G ℓ v u := by
  apply le_antisymm
  · exact le_iInf fun p => by
      calc weightedDist G ℓ u v
          ≤ ENNReal.ofReal (weightedWalkLen ℓ p.reverse) :=
            weightedDist_le_of_walk ℓ p.reverse
        _ = ENNReal.ofReal (weightedWalkLen ℓ p) := by rw [weightedWalkLen_reverse]
  · exact le_iInf fun p => by
      calc weightedDist G ℓ v u
          ≤ ENNReal.ofReal (weightedWalkLen ℓ p.reverse) :=
            weightedDist_le_of_walk ℓ p.reverse
        _ = ENNReal.ofReal (weightedWalkLen ℓ p) := by rw [weightedWalkLen_reverse]

theorem weightedDist_triangle (G : SimpleGraph V) (ℓ : EdgeLength G) (u v w : V) :
    weightedDist G ℓ u w ≤ weightedDist G ℓ u v + weightedDist G ℓ v w := by
  unfold weightedDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  calc ⨅ r : G.Walk u w, ENNReal.ofReal (weightedWalkLen ℓ r)
      ≤ ENNReal.ofReal (weightedWalkLen ℓ (p.append q)) := iInf_le _ (p.append q)
    _ = ENNReal.ofReal (weightedWalkLen ℓ p) + ENNReal.ofReal (weightedWalkLen ℓ q) := by
        rw [weightedWalkLen_append,
          ENNReal.ofReal_add (weightedWalkLen_nonneg ℓ p) (weightedWalkLen_nonneg ℓ q)]

theorem weightedDist_le_adj {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (h : G.Adj u v) :
    weightedDist G ℓ u v ≤ ENNReal.ofReal (ℓ.len s(u, v)) := by
  calc weightedDist G ℓ u v
      ≤ ENNReal.ofReal (weightedWalkLen ℓ h.toWalk) := weightedDist_le_of_walk ℓ h.toWalk
    _ = ENNReal.ofReal (ℓ.len s(u, v)) := by
        simp [SimpleGraph.Adj.toWalk, weightedWalkLen]

theorem weightedDist_ne_top_iff_reachable (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) :
    weightedDist G ℓ u v ≠ ⊤ ↔ G.Reachable u v := by
  constructor
  · intro h
    by_contra hnr
    have hE : IsEmpty (G.Walk u v) := SimpleGraph.not_reachable_iff_isEmpty_walk.mp hnr
    apply h
    unfold weightedDist
    exact iInf_of_empty _
  · intro hr
    exact hr.elim fun p =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (weightedDist_le_of_walk ℓ p)

theorem weightedDist_eq_top_of_not_reachable {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (h : ¬G.Reachable u v) :
    weightedDist G ℓ u v = ⊤ :=
  not_not.mp ((weightedDist_ne_top_iff_reachable G ℓ u v).not.mpr h)

/-- Real-valued shortest-path distance `dist_ℓ(u, v)` (`0` if unreachable; equal to the exact
shortest-path length whenever `G.Reachable u v`). -/
noncomputable def weightedDistReal (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) : ℝ :=
  (weightedDist G ℓ u v).toReal

/-- Characterization of `weightedDistReal` via `ENNReal.toReal`. -/
theorem weightedDistReal_eq_toReal (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) :
    weightedDistReal G ℓ u v = (weightedDist G ℓ u v).toReal := by
  unfold weightedDistReal; rfl

theorem weightedDistReal_nonneg (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) :
    0 ≤ weightedDistReal G ℓ u v :=
  ENNReal.toReal_nonneg

@[simp]
theorem weightedDistReal_self (G : SimpleGraph V) (ℓ : EdgeLength G) (u : V) :
    weightedDistReal G ℓ u u = 0 := by
  simp [weightedDistReal]

theorem weightedDistReal_comm (G : SimpleGraph V) (ℓ : EdgeLength G) (u v : V) :
    weightedDistReal G ℓ u v = weightedDistReal G ℓ v u := by
  simp [weightedDistReal, weightedDist_comm]

theorem weightedDistReal_le_of_walk {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (p : G.Walk u v) :
    weightedDistReal G ℓ u v ≤ weightedWalkLen ℓ p := by
  unfold weightedDistReal
  have hle := weightedDist_le_of_walk ℓ p
  calc (weightedDist G ℓ u v).toReal
      ≤ (ENNReal.ofReal (weightedWalkLen ℓ p)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = weightedWalkLen ℓ p := ENNReal.toReal_ofReal (weightedWalkLen_nonneg ℓ p)

theorem weightedDistReal_le_adj {G : SimpleGraph V} (ℓ : EdgeLength G) {u v : V}
    (h : G.Adj u v) :
    weightedDistReal G ℓ u v ≤ ℓ.len s(u, v) := by
  simpa [SimpleGraph.Adj.toWalk, weightedWalkLen] using weightedDistReal_le_of_walk ℓ h.toWalk

theorem weightedDistReal_triangle {G : SimpleGraph V} (ℓ : EdgeLength G) {u v w : V}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    weightedDistReal G ℓ u w ≤ weightedDistReal G ℓ u v + weightedDistReal G ℓ v w := by
  unfold weightedDistReal
  have h1 : weightedDist G ℓ u v ≠ ⊤ := (weightedDist_ne_top_iff_reachable G ℓ u v).mpr huv
  have h2 : weightedDist G ℓ v w ≠ ⊤ := (weightedDist_ne_top_iff_reachable G ℓ v w).mpr hvw
  have htri := weightedDist_triangle G ℓ u v w
  calc (weightedDist G ℓ u w).toReal
      ≤ (weightedDist G ℓ u v + weightedDist G ℓ v w).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) htri
    _ = (weightedDist G ℓ u v).toReal + (weightedDist G ℓ v w).toReal :=
        ENNReal.toReal_add h1 h2

/-- Closed metric ball `B(x, r) = {v ∈ V | dist_ℓ(x, v) ≤ r}` in `G` under edge lengths `ℓ`.
Note: unreachable vertices have `weightedDist = ⊤`, so for any real `r` they lie outside `B(x, r)`
(since `ENNReal.ofReal r < ⊤`). -/
noncomputable def ball [Fintype V] (G : SimpleGraph V) (ℓ : EdgeLength G) (x : V) (r : ℝ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => weightedDist G ℓ x v ≤ ENNReal.ofReal r

theorem mem_ball_iff [Fintype V] {G : SimpleGraph V} {ℓ : EdgeLength G} {x v : V} {r : ℝ} :
    v ∈ ball G ℓ x r ↔ weightedDist G ℓ x v ≤ ENNReal.ofReal r := by
  classical
  simp [ball]

theorem self_mem_ball [Fintype V] (G : SimpleGraph V) (ℓ : EdgeLength G) (x : V) (r : ℝ) :
    x ∈ ball G ℓ x r := by
  rw [mem_ball_iff, weightedDist_self]
  exact bot_le

theorem ball_mono [Fintype V] (G : SimpleGraph V) (ℓ : EdgeLength G) (x : V) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : ball G ℓ x r₁ ⊆ ball G ℓ x r₂ := by
  intro v hv
  rw [mem_ball_iff] at hv ⊢
  exact hv.trans (ENNReal.ofReal_le_ofReal hr)

theorem reachable_of_mem_ball [Fintype V] {G : SimpleGraph V} {ℓ : EdgeLength G}
    {x v : V} {r : ℝ} (hv : v ∈ ball G ℓ x r) : G.Reachable x v := by
  rw [mem_ball_iff] at hv
  have hne : weightedDist G ℓ x v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  exact (weightedDist_ne_top_iff_reachable G ℓ x v).mp hne

theorem weightedDistReal_le_of_mem_ball [Fintype V] {G : SimpleGraph V} {ℓ : EdgeLength G}
    {x v : V} {r : ℝ} (hr : 0 ≤ r) (hv : v ∈ ball G ℓ x r) :
    weightedDistReal G ℓ x v ≤ r := by
  rw [mem_ball_iff] at hv
  unfold weightedDistReal
  calc (weightedDist G ℓ x v).toReal
      ≤ (ENNReal.ofReal r).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    _ = r := ENNReal.toReal_ofReal hr

theorem mem_ball_of_reachable_of_dist_le [Fintype V] {G : SimpleGraph V} {ℓ : EdgeLength G}
    {x v : V} {r : ℝ} (hreach : G.Reachable x v) (hdist : weightedDistReal G ℓ x v ≤ r) :
    v ∈ ball G ℓ x r := by
  rw [mem_ball_iff]
  have hne : weightedDist G ℓ x v ≠ ⊤ := (weightedDist_ne_top_iff_reachable G ℓ x v).mpr hreach
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hdist

/-- On a finite vertex set, there are only finitely many simple paths between `u` and `v`. -/
theorem finite_path [Finite V] (G : SimpleGraph V) (u v : V) : Finite (G.Path u v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine Finite.of_injective (fun p : G.Path u v =>
    fun i : Fin (Fintype.card V) => p.1.support[i.1]?) ?_
  intro p q hpq
  apply Subtype.ext
  have hp_len : p.1.support.length ≤ Fintype.card V := p.2.support_nodup.length_le_card
  have hq_len : q.1.support.length ≤ Fintype.card V := q.2.support_nodup.length_le_card
  have hsup : p.1.support = q.1.support := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < Fintype.card V
    · exact congrFun hpq ⟨i, hi⟩
    · have hp' : p.1.support.length ≤ i := hp_len.trans (Nat.le_of_not_lt hi)
      have hq' : q.1.support.length ≤ i := hq_len.trans (Nat.le_of_not_lt hi)
      rw [List.getElem?_eq_none hp', List.getElem?_eq_none hq']
  exact SimpleGraph.Walk.ext_support hsup

theorem weightedDist_achieved_by_path [Finite V] (G : SimpleGraph V) (ℓ : EdgeLength G)
    {u v : V} (huv : G.Reachable u v) :
    ∃ p : G.Path u v, ENNReal.ofReal (weightedWalkLen ℓ p.1) = weightedDist G ℓ u v := by
  classical
  have hfin : Finite (G.Path u v) := finite_path G u v
  let _ : Fintype (G.Path u v) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (G.Path u v)).Nonempty :=
    huv.elim_path fun p => ⟨p, Finset.mem_univ p⟩
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ
    (fun p : G.Path u v => ENNReal.ofReal (weightedWalkLen ℓ p.1)) hne
  refine ⟨p₀, le_antisymm ?_ (weightedDist_le_of_walk ℓ p₀.1)⟩
  refine le_iInf fun w => ?_
  have hb : ENNReal.ofReal (weightedWalkLen ℓ w.bypass) ≤ ENNReal.ofReal (weightedWalkLen ℓ w) :=
    ENNReal.ofReal_le_ofReal (weightedWalkLen_bypass_le ℓ w)
  exact (hp₀ ⟨w.bypass, w.bypass_isPath⟩ (Finset.mem_univ _)).trans hb

/-- Strong diameter `diam_ℓ(K) = sup_{u, v ∈ K} dist_ℓ(u, v)` in `ℝ≥0∞`. -/
noncomputable def strongDiam (G : SimpleGraph V) (ℓ : EdgeLength G) (K : Finset V) : ENNReal :=
  K.sup fun u => K.sup fun v => weightedDist G ℓ u v

theorem weightedDist_le_strongDiam {G : SimpleGraph V} {ℓ : EdgeLength G} {K : Finset V}
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    weightedDist G ℓ u v ≤ strongDiam G ℓ K := by
  unfold strongDiam
  exact le_trans (Finset.le_sup (f := fun v => weightedDist G ℓ u v) hv)
    (Finset.le_sup (f := fun u => K.sup fun v => weightedDist G ℓ u v) hu)

theorem strongDiam_ball_le [Fintype V] (G : SimpleGraph V) (ℓ : EdgeLength G) (x : V) {r : ℝ}
    (hr : 0 ≤ r) :
    strongDiam G ℓ (ball G ℓ x r) ≤ ENNReal.ofReal (2 * r) := by
  unfold strongDiam
  refine Finset.sup_le fun u hu => Finset.sup_le fun v hv => ?_
  rw [mem_ball_iff] at hu hv
  calc weightedDist G ℓ u v
      ≤ weightedDist G ℓ u x + weightedDist G ℓ x v := weightedDist_triangle G ℓ u x v
    _ = weightedDist G ℓ x u + weightedDist G ℓ x v := by rw [weightedDist_comm]
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hu hv
    _ = ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add hr hr, two_mul]

/-- Distance from a vertex `v` to a subset `K ⊆ V`: `dist_ℓ(v, K) = ⨅ w ∈ K, dist_ℓ(v, w)`. -/
noncomputable def distToSet (G : SimpleGraph V) (ℓ : EdgeLength G) (K : Finset V) (v : V) :
    ENNReal :=
  ⨅ w ∈ K, weightedDist G ℓ v w

theorem distToSet_eq_zero_of_mem {G : SimpleGraph V} {ℓ : EdgeLength G} {K : Finset V}
    {v : V} (hv : v ∈ K) : distToSet G ℓ K v = 0 := by
  unfold distToSet
  apply le_antisymm _ bot_le
  exact le_trans (iInf₂_le v hv) (by simp)

theorem distToSet_le_of_mem {G : SimpleGraph V} {ℓ : EdgeLength G} {K : Finset V}
    (v : V) {w : V} (hw : w ∈ K) : distToSet G ℓ K v ≤ weightedDist G ℓ v w :=
  iInf₂_le w hw

theorem exists_mem_distToSet_eq {G : SimpleGraph V} (ℓ : EdgeLength G) {K : Finset V}
    (hK : K.Nonempty) (v : V) :
    ∃ w ∈ K, weightedDist G ℓ v w = distToSet G ℓ K v := by
  obtain ⟨w, hwK, hw⟩ := Finset.exists_min_image K (fun w => weightedDist G ℓ v w) hK
  refine ⟨w, hwK, le_antisymm ?_ (distToSet_le_of_mem v hwK)⟩
  unfold distToSet
  exact le_iInf₂ fun z hz => hw z hz

theorem distToSet_triangle (G : SimpleGraph V) (ℓ : EdgeLength G) (K : Finset V) (u v : V) :
    distToSet G ℓ K u ≤ weightedDist G ℓ u v + distToSet G ℓ K v := by
  unfold distToSet
  rw [ENNReal.add_iInf]
  refine le_iInf fun w => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hw => ?_
  exact le_trans (iInf₂_le w hw) (weightedDist_triangle G ℓ u v w)

end WeightedMetric

end Papers.arxiv_2602_15015
