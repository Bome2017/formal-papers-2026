module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.Defs
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k`-tier Flexible Multigraph Connectivity (`k`-tier FMGC)

Formalizes Section 4 and Theorem 1.3 of *Multi-tier Flexible Graph Connectivity*
(`arXiv:2608.28313`, `main.tex`, L127-130, L645-713):

* **Lemma 4.1** (`lem:FMGC-feasibility`, `main.tex`, L659-672): every feasible integral
  `k`-tier FMGC solution `x ∈ ℕ^E` is feasible for the relaxation `IP_{FMGC-rel}`.
* **Proposition 4.2** (`prop:FMGC-lp-rel`, `main.tex`, L675-687): variable-scaling
  equivalence between the LP relaxation of `IP_{FMGC-rel}` and the cut-based spanning-tree
  LP `LP_{FMGC-rel}`, together with an unconditional primal-dual Kruskal proof that any
  minimum `w`-weight spanning tree has weight at most `2 · OPT(LP_{FMGC-rel})`.
* **Theorem 1.3** (`thm:multi-use`, `main.tex`, L128-130, L689-713): polynomial-time
  `2`-approximation algorithm for `k`-tier FMGC via Kruskal's MST algorithm
  (`Cslib.Algorithms.Lean.Kruskal.kruskalGraph`).
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section FMGCDefs

/-- Feasibility of a non-negative integral multiplicity vector `x : Sym2 V → ℕ` for
`k`-tier FMGC: every nontrivial cut `∅ ≠ R ⊂neq V` satisfies `x(δ_{T_i}(R)) ≥ q_i`
for some tier `i` (`main.tex`, L127, L646). -/
def IsFMGCFeasible {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (x : Sym2 V → ℕ) : Prop :=
  ∀ R : Finset V, IsNonTrivialCut R →
    ∃ i : Fin k, Q.req i ≤ ∑ e ∈ tierCutEdges T G.edgeFinset R i, x e

/-- Characterization of `IsFMGCFeasible`. -/
lemma isFMGCFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {x : Sym2 V → ℕ} :
    IsFMGCFeasible T Q x ↔
      ∀ R : Finset V, IsNonTrivialCut R →
        ∃ i : Fin k, Q.req i ≤ ∑ e ∈ tierCutEdges T G.edgeFinset R i, x e :=
  Iff.rfl

/-- Cost `∑_{e ∈ E} c_e x_e` of an integral FMGC solution `x : Sym2 V → ℕ` (`main.tex`, L646). -/
def fmgcCost {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → ℝ)
    (x : Sym2 V → ℕ) : ℝ :=
  ∑ e ∈ G.edgeFinset, c e * (x e : ℝ)

/-- Expansion of `fmgcCost` as a sum over `G.edgeFinset`. -/
lemma fmgcCost_eq_sum {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → ℝ)
    (x : Sym2 V → ℕ) : fmgcCost G c x = ∑ e ∈ G.edgeFinset, c e * (x e : ℝ) := by
  rfl

/-- Objective cost `∑_{e ∈ E} c_e x_e` of a real vector `x : Sym2 V → ℝ`. -/
def fmgcRealCost {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → ℝ)
    (x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, c e * x e

/-- Expansion of `fmgcRealCost` as a sum over `G.edgeFinset`. -/
lemma fmgcRealCost_eq_sum {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → ℝ)
    (x : Sym2 V → ℝ) : fmgcRealCost G c x = ∑ e ∈ G.edgeFinset, c e * x e := by
  rfl

/-- Feasibility of a real vector `x : Sym2 V → ℝ` for the LP relaxation of `IP_{FMGC-rel}`
(`eq:IP-FMGC-rel`, `main.tex`, L649-656). -/
def IsFMGCRelLPFeasible {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e) ∧
    ∀ R : Finset V, IsNonTrivialCut R →
      1 ≤ ∑ i : Fin k, edgeWeight x (sliceCutEdges T G.edgeFinset R i) / (Q.req i : ℝ)

/-- Characterization of `IsFMGCRelLPFeasible`. -/
lemma isFMGCRelLPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {x : Sym2 V → ℝ} :
    IsFMGCRelLPFeasible T Q x ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e) ∧
        ∀ R : Finset V, IsNonTrivialCut R →
          1 ≤ ∑ i : Fin k, edgeWeight x (sliceCutEdges T G.edgeFinset R i) / (Q.req i : ℝ) :=
  Iff.rfl

/-- Feasibility of an integral vector `x : Sym2 V → ℕ` for `IP_{FMGC-rel}`
(`eq:IP-FMGC-rel`, `main.tex`, L649-656). -/
def IsFMGCRelIPFeasible {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (x : Sym2 V → ℕ) : Prop :=
  IsFMGCRelLPFeasible T Q (fun e ↦ (x e : ℝ))

/-- Characterization of `IsFMGCRelIPFeasible`. -/
lemma isFMGCRelIPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {x : Sym2 V → ℕ} :
    IsFMGCRelIPFeasible T Q x ↔ IsFMGCRelLPFeasible T Q (fun e ↦ (x e : ℝ)) :=
  Iff.rfl

/-- Feasibility for the cut-based spanning-tree LP `LP_{FMGC-rel}` (`eq:LP-FMGC-rel`,
`main.tex`, L677-681): `y_e ≥ 0` and `y(δ(R)) ≥ 1` for every nontrivial cut `R`. -/
def IsSpanningTreeCutLPFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (y : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ y e) ∧
    ∀ R : Finset V, IsNonTrivialCut R → 1 ≤ edgeWeight y (cutEdges G.edgeFinset R)

/-- Characterization of `IsSpanningTreeCutLPFeasible`. -/
lemma isSpanningTreeCutLPFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {y : Sym2 V → ℝ} :
    IsSpanningTreeCutLPFeasible G y ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ y e) ∧
        ∀ R : Finset V, IsNonTrivialCut R → 1 ≤ edgeWeight y (cutEdges G.edgeFinset R) :=
  Iff.rfl

/-- Scaled spanning-tree edge weights `w_e = q_i · c_e` for `e ∈ S_i` (`main.tex`, L682). -/
def fmgcScaledWeight {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (hk : 0 < k) (c : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  (Q.req (T.tierIndex hk e) : ℝ) * c e

/-- Variable transformation `y_e = x_e / q_i` (`e ∈ S_i`) from `IP_{FMGC-rel}` LP to
`LP_{FMGC-rel}` (`main.tex`, L685). -/
noncomputable def fmgcToCutLP {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (hk : 0 < k) (x : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  x e / (Q.req (T.tierIndex hk e) : ℝ)

/-- Inverse variable transformation `x_e = q_i · y_e` (`e ∈ S_i`) from `LP_{FMGC-rel}` to
`IP_{FMGC-rel}` LP (`main.tex`, L685). -/
def cutLPToFMGC {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (hk : 0 < k) (y : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  (Q.req (T.tierIndex hk e) : ℝ) * y e

end FMGCDefs

section Lemma41AndProp42Part1

private lemma sliceCutEdges_pairwiseDisjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (R : Finset V) (s : Finset (Fin k)) :
    Set.PairwiseDisjoint (s : Set (Fin k)) (fun i ↦ sliceCutEdges T G.edgeFinset R i) := by
  intro a _ b _ hab
  change Disjoint (sliceCutEdges T G.edgeFinset R a) (sliceCutEdges T G.edgeFinset R b)
  rw [sliceCutEdges_eq_cutEdges_inter, sliceCutEdges_eq_cutEdges_inter]
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    (T.slice_pairwiseDisjoint (Set.mem_univ a) (Set.mem_univ b) hab)

/-- **Lemma 4.1** (`lem:FMGC-feasibility`, `main.tex`, L659-672): every feasible integral
solution `x ∈ ℕ^E` for `k`-tier FMGC (with `q₁ > 0`) is feasible for `IP_{FMGC-rel}`. -/
theorem fmgc_rel_ip_feasible_of_fmgc_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (T : TierSystem G k) (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩)
    {x : Sym2 V → ℕ} (hx : IsFMGCFeasible T Q x) :
    IsFMGCRelIPFeasible T Q x := by
  rw [isFMGCRelIPFeasible_iff, isFMGCRelLPFeasible_iff]
  refine ⟨fun _ _ ↦ Nat.cast_nonneg _, fun R hR ↦ ?_⟩
  obtain ⟨j, hj⟩ := hx R hR
  have hqpos : ∀ i : Fin k, (0 : ℝ) < (Q.req i : ℝ) := fun i ↦ by
    have hle : Q.req ⟨0, hk⟩ ≤ Q.req i :=
      Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
    exact_mod_cast lt_of_lt_of_le hq0 hle
  have hdecomp :
      tierCutEdges T G.edgeFinset R j =
        (Finset.univ.filter (fun i : Fin k ↦ i ≤ j)).biUnion
          (fun i ↦ sliceCutEdges T G.edgeFinset R i) := by
    rw [tierCutEdges_eq_cutEdges_inter, ← T.biUnion_slice_le j, Finset.inter_biUnion]
    refine Finset.biUnion_congr rfl fun i _ ↦ (sliceCutEdges_eq_cutEdges_inter T _ R i).symm
  have hdisj := sliceCutEdges_pairwiseDisjoint T R (Finset.univ.filter (fun i : Fin k ↦ i ≤ j))
  have hsum_tier :
      (∑ e ∈ tierCutEdges T G.edgeFinset R j, (x e : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j),
          edgeWeight (fun e ↦ (x e : ℝ)) (sliceCutEdges T G.edgeFinset R i) := by
    rw [hdecomp, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ (edgeWeight_eq_sum _ _).symm
  have h1 : (1 : ℝ) ≤ (∑ e ∈ tierCutEdges T G.edgeFinset R j, (x e : ℝ)) / (Q.req j : ℝ) := by
    rw [one_le_div (hqpos j)]
    exact_mod_cast hj
  calc
    (1 : ℝ) ≤ (∑ e ∈ tierCutEdges T G.edgeFinset R j, (x e : ℝ)) / (Q.req j : ℝ) := h1
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j),
          edgeWeight (fun e ↦ (x e : ℝ)) (sliceCutEdges T G.edgeFinset R i) / (Q.req j : ℝ) := by
          rw [hsum_tier, Finset.sum_div]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j),
          edgeWeight (fun e ↦ (x e : ℝ)) (sliceCutEdges T G.edgeFinset R i) / (Q.req i : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hij : i ≤ j := (Finset.mem_filter.mp hi).2
          exact div_le_div_of_nonneg_left
            (edgeWeight_nonneg fun _ _ ↦ Nat.cast_nonneg _) (hqpos i)
            (by exact_mod_cast Q.mono hij)
    _ ≤ ∑ i : Fin k,
          edgeWeight (fun e ↦ (x e : ℝ)) (sliceCutEdges T G.edgeFinset R i) / (Q.req i : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ ?_
          exact div_nonneg (edgeWeight_nonneg fun _ _ ↦ Nat.cast_nonneg _) (hqpos i).le

/-- **Proposition 4.2, Part 1 (Forward direction)** (`prop:FMGC-lp-rel`, `main.tex`, L675-685):
`y_e = x_e / q_i` (`e ∈ S_i`) maps every feasible solution `x` of the LP relaxation of
`IP_{FMGC-rel}` to a feasible solution `y` of `LP_{FMGC-rel}` with identical objective value. -/
theorem fmgcToCutLP_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (hq0 : 0 < Q.req ⟨0, hk⟩) (c : Sym2 V → ℝ) {x : Sym2 V → ℝ}
    (hx : IsFMGCRelLPFeasible T Q x) :
    IsSpanningTreeCutLPFeasible G (fmgcToCutLP T Q hk x) ∧
      fmgcRealCost G (fmgcScaledWeight T Q hk c) (fmgcToCutLP T Q hk x) =
        fmgcRealCost G c x := by
  have hqpos : ∀ i : Fin k, (0 : ℝ) < (Q.req i : ℝ) := fun i ↦ by
    have hle : Q.req ⟨0, hk⟩ ≤ Q.req i :=
      Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
    exact_mod_cast lt_of_lt_of_le hq0 hle
  rw [isFMGCRelLPFeasible_iff] at hx
  refine ⟨isSpanningTreeCutLPFeasible_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro e he
    exact div_nonneg (hx.1 e he) (hqpos _).le
  · intro R hR
    have hdecomp :
        cutEdges G.edgeFinset R =
          Finset.univ.biUnion (fun i : Fin k ↦ sliceCutEdges T G.edgeFinset R i) := by
      conv_lhs => rw [← T.biUnion_slice_univ hk, cutEdges_biUnion]
      refine Finset.biUnion_congr rfl fun i _ ↦ ?_
      rw [sliceCutEdges_eq_cutEdges_inter, ← cutEdges_inter,
        Finset.inter_eq_right.mpr (T.slice_subset_edges i)]
    have hdisj := sliceCutEdges_pairwiseDisjoint T R Finset.univ
    rw [edgeWeight_eq_sum, hdecomp, Finset.sum_biUnion hdisj]
    have hcongr :
        (∑ i : Fin k, ∑ e ∈ sliceCutEdges T G.edgeFinset R i, fmgcToCutLP T Q hk x e) =
          ∑ i : Fin k, edgeWeight x (sliceCutEdges T G.edgeFinset R i) / (Q.req i : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edgeWeight_eq_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heS : e ∈ T.slice i :=
        (Finset.mem_inter.mp ((sliceCutEdges_eq_cutEdges_inter T _ R i) ▸ he)).2
      have heE : e ∈ G.edgeFinset := T.slice_subset_edges i heS
      have hidx : T.tierIndex hk e = i := (T.mem_slice_iff_tierIndex_eq hk heE i).mp heS
      unfold fmgcToCutLP
      rw [hidx]
    rw [hcongr]
    exact hx.2 R hR
  · rw [fmgcRealCost_eq_sum, fmgcRealCost_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    unfold fmgcScaledWeight fmgcToCutLP
    have hne : (Q.req (T.tierIndex hk e) : ℝ) ≠ 0 := (hqpos _).ne'
    field_simp [hne]

/-- **Proposition 4.2, Part 1 (Backward direction)** (`prop:FMGC-lp-rel`, `main.tex`, L675-685):
`x_e = q_i · y_e` (`e ∈ S_i`) maps every feasible solution `y` of `LP_{FMGC-rel}` to a feasible
solution `x` of the LP relaxation of `IP_{FMGC-rel}` with identical objective value. -/
theorem cutLPToFMGC_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (hq0 : 0 < Q.req ⟨0, hk⟩) (c : Sym2 V → ℝ) {y : Sym2 V → ℝ}
    (hy : IsSpanningTreeCutLPFeasible G y) :
    IsFMGCRelLPFeasible T Q (cutLPToFMGC T Q hk y) ∧
      fmgcRealCost G c (cutLPToFMGC T Q hk y) =
        fmgcRealCost G (fmgcScaledWeight T Q hk c) y := by
  have hqpos : ∀ i : Fin k, (0 : ℝ) < (Q.req i : ℝ) := fun i ↦ by
    have hle : Q.req ⟨0, hk⟩ ≤ Q.req i :=
      Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
    exact_mod_cast lt_of_lt_of_le hq0 hle
  rw [isSpanningTreeCutLPFeasible_iff] at hy
  refine ⟨isFMGCRelLPFeasible_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro e he
    exact mul_nonneg (hqpos _).le (hy.1 e he)
  · intro R hR
    have hdecomp :
        cutEdges G.edgeFinset R =
          Finset.univ.biUnion (fun i : Fin k ↦ sliceCutEdges T G.edgeFinset R i) := by
      conv_lhs => rw [← T.biUnion_slice_univ hk, cutEdges_biUnion]
      refine Finset.biUnion_congr rfl fun i _ ↦ ?_
      rw [sliceCutEdges_eq_cutEdges_inter, ← cutEdges_inter,
        Finset.inter_eq_right.mpr (T.slice_subset_edges i)]
    have hdisj := sliceCutEdges_pairwiseDisjoint T R Finset.univ
    have hcongr :
        (∑ i : Fin k,
          edgeWeight (cutLPToFMGC T Q hk y) (sliceCutEdges T G.edgeFinset R i) / (Q.req i : ℝ)) =
          edgeWeight y (cutEdges G.edgeFinset R) := by
      rw [edgeWeight_eq_sum, hdecomp, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edgeWeight_eq_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heS : e ∈ T.slice i :=
        (Finset.mem_inter.mp ((sliceCutEdges_eq_cutEdges_inter T _ R i) ▸ he)).2
      have heE : e ∈ G.edgeFinset := T.slice_subset_edges i heS
      have hidx : T.tierIndex hk e = i := (T.mem_slice_iff_tierIndex_eq hk heE i).mp heS
      unfold cutLPToFMGC
      rw [hidx, mul_div_cancel_left₀ _ (hqpos i).ne']
    rw [hcongr]
    exact hy.2 R hR
  · rw [fmgcRealCost_eq_sum, fmgcRealCost_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    unfold fmgcScaledWeight cutLPToFMGC
    ring

end Lemma41AndProp42Part1

section SpanningTreeCutLPIntegralityGap

/-- Subgraph formed by the first `r` edges of a list `L` of graph edges. -/
private def prefixGraph {V : Type*} [DecidableEq V] (L : List (Sym2 V)) (r : ℕ) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((L.take r).toFinset : Set (Sym2 V))

private lemma prefixGraph_le_of_subset {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {L : List (Sym2 V)} (hL : ∀ e ∈ L, e ∈ T.edgeSet) (r : ℕ) :
    prefixGraph L r ≤ T := by
  intro u v huv
  rcases huv with ⟨he, _⟩
  have hmem : s(u, v) ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp he)
  exact hL s(u, v) hmem

private lemma prefixGraph_zero {V : Type*} [DecidableEq V] (L : List (Sym2 V)) :
    prefixGraph L 0 = ⊥ := by
  ext u v
  simp [prefixGraph]

private lemma prefixGraph_succ {V : Type*} [DecidableEq V] {L : List (Sym2 V)} {r : ℕ}
    (hr : r < L.length) {u v : V} (he : L[r] = s(u, v)) :
    prefixGraph L (r + 1) = prefixGraph L r ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
  ext a b
  simp only [prefixGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.sup_adj, Set.mem_singleton_iff,
    Finset.mem_coe, List.mem_toFinset, List.take_succ_eq_append_getElem hr, List.mem_append,
    List.mem_singleton, he]
  constructor
  · rintro ⟨hmem | hEq, hab⟩
    · exact .inl ⟨hmem, hab⟩
    · exact .inr ⟨hEq, hab⟩
  · rintro (⟨hmem, hab⟩ | ⟨hEq, hab⟩)
    · exact ⟨.inl hmem, hab⟩
    · exact ⟨.inr hEq, hab⟩

private lemma reachable_sup_singleEdge_iff {V : Type*} (H : SimpleGraph V) {u v x y : V}
    (huv : u ≠ v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable x y ↔
      H.Reachable x y ∨
        (H.Reachable x u ∧ H.Reachable v y) ∨
        (H.Reachable x v ∧ H.Reachable u y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .inl .rfl
    | @cons a b c hadj _ ih =>
      rcases hadj with hH | ⟨hEq, _⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl (hH.reachable.trans h1)
        · exact .inr (.inl ⟨hH.reachable.trans h1, h2⟩)
        · exact .inr (.inr ⟨hH.reachable.trans h1, h2⟩)
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact .inr (.inl ⟨.rfl, h1⟩)
          · exact .inr (.inl ⟨.rfl, h2⟩)
          · exact .inl h2
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact .inr (.inr ⟨.rfl, h1⟩)
          · exact .inl h2
          · exact .inr (.inr ⟨.rfl, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · have hadj : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
        Or.inr ⟨rfl, huv⟩
      exact (h1.mono le_sup_left).trans (hadj.reachable.trans (h2.mono le_sup_left))
    · have hadj : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj v u :=
        Or.inr ⟨Sym2.eq_swap, huv.symm⟩
      exact (h1.mono le_sup_left).trans (hadj.reachable.trans (h2.mono le_sup_left))

private lemma card_connectedComponent_sup_edge {V : Type*} [Finite V]
    (H : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnot : ¬ H.Reachable u v) :
    Nat.card (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).ConnectedComponent + 1 =
      Nat.card H.ConnectedComponent := by
  classical
  let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let φ : H.ConnectedComponent → H'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE le_sup_left)
  let cu : H.ConnectedComponent := H.connectedComponentMk u
  let cv : H.ConnectedComponent := H.connectedComponentMk v
  have hcuv : cu ≠ cv := by
    intro h
    exact hnot (SimpleGraph.ConnectedComponent.exact h)
  have hφ_eq : ∀ c₁ c₂ : H.ConnectedComponent,
      φ c₁ = φ c₂ ↔ c₁ = c₂ ∨ (c₁ = cu ∧ c₂ = cv) ∨ (c₁ = cv ∧ c₂ = cu) := by
    intro c₁ c₂
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | h y =>
        simp only [φ, cu, cv, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.Hom.ofLE_apply,
          SimpleGraph.ConnectedComponent.eq]
        rw [reachable_sup_singleEdge_iff H huv]
        constructor
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact .inl h
          · exact .inr (.inl ⟨h1, h2.symm⟩)
          · exact .inr (.inr ⟨h1, h2.symm⟩)
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact .inl h
          · exact .inr (.inl ⟨h1, h2.symm⟩)
          · exact .inr (.inr ⟨h1, h2.symm⟩)
  have hcard : Fintype.card H'.ConnectedComponent =
      (Finset.univ.erase cv : Finset H.ConnectedComponent).card := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun c _ ↦ φ c) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : c₁ ≠ cv := (Finset.mem_erase.mp hc₁).1
      have h2 : c₂ ≠ cv := (Finset.mem_erase.mp hc₂).1
      rcases (hφ_eq c₁ c₂).mp heq with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h h2
      · exact absurd h h1
    · intro d _
      induction d using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        by_cases hxv : H.connectedComponentMk x = cv
        · refine ⟨cu, Finset.mem_erase.mpr ⟨hcuv, Finset.mem_univ _⟩, ?_⟩
          have hstep : φ cu = φ cv := (hφ_eq cu cv).mpr (.inr (.inl ⟨rfl, rfl⟩))
          rw [hstep, ← hxv]
          rfl
        · exact ⟨H.connectedComponentMk x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩, rfl⟩
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ cv), Finset.card_univ]
  have hpos : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩
  omega

private lemma card_connectedComponent_prefixGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hTree : T.IsTree) {L : List (Sym2 V)}
    (hLnd : L.Nodup) (hLsub : ∀ e ∈ L, e ∈ T.edgeSet) :
    ∀ r ≤ L.length, Nat.card (prefixGraph L r).ConnectedComponent + r = Fintype.card V := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [prefixGraph_zero, add_zero]
    have e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
      { toFun := (⊥ : SimpleGraph V).connectedComponentMk
        invFun := SimpleGraph.ConnectedComponent.lift id (fun _ _ w _ ↦ by
          cases w with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj)
        left_inv := fun _ ↦ rfl
        right_inv := fun c ↦ by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h x => rfl }
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  | succ r ih =>
    intro hr
    have hrlt : r < L.length := by omega
    have hmem : L[r] ∈ T.edgeSet := hLsub _ (List.getElem_mem hrlt)
    generalize he : L[r] = e at hmem
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : T.Adj u v := by simpa [SimpleGraph.mem_edgeSet] using hmem
      have huv : u ≠ v := hadj.ne
      have hnot_take : s(u, v) ∉ L.take r := by
        intro hmem_take
        rw [List.mem_iff_getElem] at hmem_take
        rcases hmem_take with ⟨j, hj, hjeq⟩
        have hjlt : j < r := by
          have := List.length_take_le r L
          omega
        have hjL : j < L.length := lt_trans hjlt hrlt
        rw [List.getElem_take] at hjeq
        have hEqIdx : j = r :=
          (List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨j, hjL⟩) (a₂ := ⟨r, hrlt⟩)
            (by simpa [he] using hjeq) |> congrArg Fin.val
        omega
      have hnot_reach : ¬ (prefixGraph L r).Reachable u v := by
        intro hreach
        obtain ⟨p, hp⟩ := hreach.exists_isPath
        have hleT : prefixGraph L r ≤ T := prefixGraph_le_of_subset hLsub r
        let pT : T.Walk u v := p.mapLe hleT
        have hpT : pT.IsPath := hp.mapLe hleT
        have h1 : SimpleGraph.Walk.IsPath (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) := by
          simp [SimpleGraph.Walk.isPath_def, huv]
        have huniq := hTree.existsUnique_path u v
        have hpeq : pT = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
          huniq.unique hpT h1
        have he_in : s(u, v) ∈ pT.edges := by
          rw [hpeq]
          simp
        have he_in_p : s(u, v) ∈ p.edges := by
          simpa [pT, SimpleGraph.Walk.edges_map] using he_in
        have he_edge : s(u, v) ∈ (prefixGraph L r).edgeSet := p.edges_subset_edgeSet he_in_p
        exact hnot_take (List.mem_toFinset.mp he_edge.1)
      have hstep := card_connectedComponent_sup_edge (prefixGraph L r) huv hnot_reach
      rw [prefixGraph_succ hrlt he]
      have ih' := ih (by omega)
      omega

private lemma sum_range_sub (t : ℕ → ℝ) (m : ℕ) :
    ∑ r ∈ Finset.range m, (t (r + 1) - t r) = t m - t 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma list_map_sum_eq_sum_range {α : Type*} (L : List α) (w : α → ℝ) :
    (L.map w).sum = ∑ r : Fin L.length, w L[r.val] := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

private lemma telescoping_dual_sum (t : ℕ → ℝ) (ht0 : t 0 = 0) (m : ℕ) :
    ∑ r ∈ Finset.range m, (t (r + 1) - t r) * ((m + 1 - r : ℕ) : ℝ) =
      t m + ∑ r ∈ Finset.range m, t (r + 1) := by
  induction m with
  | zero => simp [ht0]
  | succ m ih =>
    have hprev :
        ∑ r ∈ Finset.range m, (t (r + 1) - t r) * ((m + 1 + 1 - r : ℕ) : ℝ) =
          (∑ r ∈ Finset.range m, (t (r + 1) - t r) * ((m + 1 - r : ℕ) : ℝ)) +
            ∑ r ∈ Finset.range m, (t (r + 1) - t r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      have hcast : ((m + 1 + 1 - r : ℕ) : ℝ) = ((m + 1 - r : ℕ) : ℝ) + 1 := by
        have hnat : m + 1 + 1 - r = (m + 1 - r) + 1 := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hcast]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev, ih, sum_range_sub, ht0]
    have hlast : ((m + 1 + 1 - m : ℕ) : ℝ) = 2 := by
      have : m + 1 + 1 - m = 2 := by omega
      rw [this]; norm_num
    rw [hlast]
    ring

/-- **Proposition 4.2, Part 2 (Cut-based spanning-tree LP integrality gap ≤ 2)**
(`prop:FMGC-lp-rel`, `main.tex`, L682-686; [Vazirani 2001, Theorem 22.9]):
for every connected graph `G`, non-negative edge weights `w`, minimum spanning tree `T`,
and cut-LP feasible vector `y`, `w(T) ≤ 2 · ∑_{e ∈ E} w_e y_e`. Proved unconditionally
under standard Lean axioms via primal-dual Kruskal moat-growing. -/
theorem mst_weight_le_two_mul_cutLP {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (hMST : G.IsMST w T) {y : Sym2 V → ℝ} (hy : IsSpanningTreeCutLPFeasible G y) :
    SimpleGraph.edgeWeightSum T w ≤ 2 * fmgcRealCost G w y := by
  classical
  have : Fintype T.edgeSet := Fintype.ofFinite _
  rw [isSpanningTreeCutLPFeasible_iff] at hy
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, fmgcRealCost_eq_sum]
  rcases lt_or_ge (Fintype.card V) 2 with hV1 | hV2
  · have hTempty : T.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : T.Adj u v := (SimpleGraph.mem_edgeFinset).mp he
        have hne : u ≠ v := hadj.ne
        have hle : 2 ≤ Fintype.card V := by
          have : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          rw [Finset.card_pair hne] at this
          exact this
        omega
    rw [hTempty, Finset.sum_empty]
    have hnonneg : 0 ≤ ∑ e ∈ G.edgeFinset, w e * y e :=
      Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e he) (hy.1 e he)
    linarith
  · let leB : Sym2 V → Sym2 V → Bool := fun e₁ e₂ ↦ decide (w e₁ ≤ w e₂)
    let L : List (Sym2 V) := T.edgeFinset.toList.mergeSort leB
    have hperm : L.Perm T.edgeFinset.toList := List.mergeSort_perm _ _
    have hLnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hLmem : ∀ e, e ∈ L ↔ e ∈ T.edgeFinset := fun e ↦ by
      rw [hperm.mem_iff, Finset.mem_toList]
    have hLsub : ∀ e ∈ L, e ∈ T.edgeSet := fun e he ↦
      (SimpleGraph.mem_edgeFinset).mp ((hLmem e).mp he)
    have hLsorted : L.Pairwise (fun e₁ e₂ ↦ w e₁ ≤ w e₂) := by
      have hp := List.pairwise_mergeSort (le := leB)
        (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b ↦ by cases le_total (w a) (w b) <;> simp [leB, *])
        T.edgeFinset.toList
      exact hp.imp fun h ↦ of_decide_eq_true h
    have hLsum : (∑ e ∈ T.edgeFinset, w e) = (L.map w).sum := by
      rw [(hperm.map w).sum_eq]
      change (T.edgeFinset.val.map w).sum = _
      rw [← T.edgeFinset.coe_toList]
      rfl
    have hcard_cc := card_connectedComponent_prefixGraph hMST.1.2 hLnd hLsub
    have hprefix_top : prefixGraph L L.length = T := by
      ext u v
      simp only [prefixGraph, List.take_length, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
        List.mem_toFinset, hLmem, SimpleGraph.mem_edgeFinset]
      exact ⟨And.left, fun h ↦ ⟨h, h.ne⟩⟩
    have hTcc : Nat.card (prefixGraph L L.length).ConnectedComponent = 1 := by
      rw [hprefix_top]
      have : Unique T.ConnectedComponent :=
        { default := T.connectedComponentMk (Fintype.equivFin V |>.symm ⟨0, by omega⟩)
          uniq := fun c ↦ by
            induction c using SimpleGraph.ConnectedComponent.ind with
            | h x =>
              exact SimpleGraph.ConnectedComponent.sound (hMST.1.2.connected x _) }
      exact Nat.card_unique
    set m := L.length with hm_def
    have hm_eq : m + 1 = Fintype.card V := by
      have h := hcard_cc m le_rfl
      rw [hTcc] at h
      omega
    let t : ℕ → ℝ := fun r ↦ if h : 0 < r ∧ r ≤ L.length then w (L[r - 1]'(by omega)) else 0
    have ht0 : t 0 = 0 := by simp [t]
    have ht_succ : ∀ (r : ℕ) (hr : r < m), t (r + 1) = w (L[r]'(hm_def ▸ hr)) := fun r hr ↦ by
      have hrL : r < L.length := hm_def ▸ hr
      simp [t, hrL]
    have ht_mono : ∀ r < m, t r ≤ t (r + 1) := by
      intro r hr
      rw [ht_succ r hr]
      cases r with
      | zero =>
        rw [ht0]
        exact hw _ (SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hMST.1.1 (hLsub _ (List.getElem_mem hr))))
      | succ r' =>
        rw [ht_succ r' (by omega)]
        exact List.pairwise_iff_getElem.mp hLsorted r' (r' + 1) (by omega) hr (by omega)
    have hsum_t : ∑ r ∈ Finset.range m, t (r + 1) = ∑ e ∈ T.edgeFinset, w e := by
      rw [hLsum, list_map_sum_eq_sum_range L w, ← Fin.sum_univ_eq_sum_range (fun r ↦ t (r + 1)) m]
      refine Finset.sum_congr rfl fun r _ ↦ ht_succ r.val r.isLt
    have htm_nonneg : 0 ≤ t m := by
      cases hm0 : m with
      | zero => rw [ht0]
      | succ m' =>
        rw [ht_succ m' (by omega)]
        exact hw _ (SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hMST.1.1 (hLsub _ (List.getElem_mem (by omega)))))
    have hcycle : ∀ r < m, ∀ u v : V, G.Adj u v → ¬ (prefixGraph L r).Reachable u v →
        t (r + 1) ≤ w s(u, v) := by
      intro r hr u v hadj hnot
      rw [ht_succ r hr]
      by_cases hinT : s(u, v) ∈ T.edgeSet
      · have hinL : s(u, v) ∈ L := (hLmem _).mpr (SimpleGraph.mem_edgeFinset.mpr hinT)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hinL
        have hge : r ≤ j := by
          by_contra hlt
          push Not at hlt
          have hadj_r : (prefixGraph L r).Adj u v := by
            refine ⟨List.mem_toFinset.mpr ?_, hadj.ne⟩
            rw [List.mem_iff_getElem]
            refine ⟨j, by rw [List.length_take]; omega, ?_⟩
            rw [List.getElem_take, hjeq]
          exact hnot hadj_r.reachable
        rcases eq_or_lt_of_le hge with rfl | hlt
        · rw [hjeq]
        · rw [← hjeq]
          exact List.pairwise_iff_getElem.mp hLsorted r j hr hj hlt
      · let S : Finset V := Finset.univ.filter fun x ↦ (prefixGraph L r).Reachable u x
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
        have hvS : v ∉ S := by simpa [S] using hnot
        obtain ⟨e', hout, _, hsp', hsum'⟩ := hMST.1.swap_edge huS hvS hadj hinT w
        have hle_w : w e' ≤ w s(u, v) := by
          have hopt := hMST.2 _ hsp'
          linarith
        have he'T : e' ∈ T.edgeSet := hout.mem_edgeSet
        have he'L : e' ∈ L := (hLmem _).mpr (SimpleGraph.mem_edgeFinset.mpr he'T)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp he'L
        have hge : r ≤ j := by
          by_contra hlt
          push Not at hlt
          rcases hout with ⟨_, a, haS, b, hbS, rfl⟩
          have hadj_r : (prefixGraph L r).Adj a b := by
            have hab_ne : a ≠ b := fun h ↦ hbS (h ▸ haS)
            refine ⟨List.mem_toFinset.mpr ?_, hab_ne⟩
            rw [List.mem_iff_getElem]
            refine ⟨j, by rw [List.length_take]; omega, ?_⟩
            rw [List.getElem_take, hjeq]
          have hua : (prefixGraph L r).Reachable u a := (Finset.mem_filter.mp haS).2
          have hub : (prefixGraph L r).Reachable u b := hua.trans hadj_r.reachable
          exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub⟩)
        have hLr_le : w L[r] ≤ w e' := by
          rcases eq_or_lt_of_le hge with rfl | hlt
          · rw [hjeq]
          · rw [← hjeq]
            exact List.pairwise_iff_getElem.mp hLsorted r j hr hj hlt
        exact hLr_le.trans hle_w
    let compSet (r : ℕ) (c : (prefixGraph L r).ConnectedComponent) : Finset V :=
      Finset.univ.filter fun x ↦ (prefixGraph L r).connectedComponentMk x = c
    have hftCC : ∀ r, Fintype (prefixGraph L r).ConnectedComponent := fun _ ↦ Fintype.ofFinite _
    have hcomp_nt : ∀ r < m, ∀ c : (prefixGraph L r).ConnectedComponent,
        IsNonTrivialCut (compSet r c) := by
      intro r hr c
      refine ⟨?_, ?_⟩
      · induction c using SimpleGraph.ConnectedComponent.ind with
        | h x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · intro huniv
        have hcard_ge2 : 2 ≤ @Fintype.card _ (hftCC r) := by
          have := hcard_cc r (by omega)
          rw [@Nat.card_eq_fintype_card _ (hftCC r)] at this
          omega
        obtain ⟨c', hc'ne⟩ : ∃ c', c' ≠ c := by
          by_contra hall
          push Not at hall
          have hsub : Subsingleton (prefixGraph L r).ConnectedComponent :=
            ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
          have hle1 := (@Fintype.card_le_one_iff_subsingleton _ (hftCC r)).mpr hsub
          omega
        induction c' using SimpleGraph.ConnectedComponent.ind with
        | h x =>
          have hx : x ∈ compSet r c := huniv ▸ Finset.mem_univ x
          exact hc'ne (Finset.mem_filter.mp hx).2
    have hstep_lb :
        ∑ e ∈ T.edgeFinset, w e ≤
          ∑ r ∈ Finset.range m, (t (r + 1) - t r) *
            ∑ c ∈ (hftCC r).elems,
              edgeWeight y (cutEdges G.edgeFinset (compSet r c)) := by
      calc
        ∑ e ∈ T.edgeFinset, w e
            ≤ t m + ∑ r ∈ Finset.range m, t (r + 1) := by linarith [hsum_t, htm_nonneg]
        _ = ∑ r ∈ Finset.range m, (t (r + 1) - t r) * ((m + 1 - r : ℕ) : ℝ) :=
            (telescoping_dual_sum t ht0 m).symm
        _ = ∑ r ∈ Finset.range m, (t (r + 1) - t r) *
              ((hftCC r).elems.card : ℝ) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrm : r < m := Finset.mem_range.mp hr
            have hcc := hcard_cc r (by omega)
            rw [@Nat.card_eq_fintype_card _ (hftCC r)] at hcc
            have hEq : m + 1 - r = (hftCC r).elems.card := by
              change m + 1 - r = @Fintype.card _ (hftCC r)
              omega
            rw [hEq]
        _ ≤ ∑ r ∈ Finset.range m, (t (r + 1) - t r) *
              ∑ c ∈ (hftCC r).elems,
                edgeWeight y (cutEdges G.edgeFinset (compSet r c)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrm : r < m := Finset.mem_range.mp hr
            refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (ht_mono r hrm))
            calc
              ((hftCC r).elems.card : ℝ)
                  = ∑ _c ∈ (hftCC r).elems, (1 : ℝ) := by simp
              _ ≤ ∑ c ∈ (hftCC r).elems,
                    edgeWeight y (cutEdges G.edgeFinset (compSet r c)) :=
                  Finset.sum_le_sum fun c _ ↦ hy.2 (compSet r c) (hcomp_nt r hrm c)
    have hswap :
        (∑ r ∈ Finset.range m, (t (r + 1) - t r) *
          ∑ c ∈ (hftCC r).elems,
            edgeWeight y (cutEdges G.edgeFinset (compSet r c))) =
        ∑ e ∈ G.edgeFinset,
          (∑ r ∈ Finset.range m, (t (r + 1) - t r) *
            (((hftCC r).elems.filter fun c ↦
              e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ)) * y e := by
      have hinner : ∀ r ∈ Finset.range m,
          (∑ c ∈ (hftCC r).elems,
            edgeWeight y (cutEdges G.edgeFinset (compSet r c))) =
          ∑ e ∈ G.edgeFinset,
            (((hftCC r).elems.filter fun c ↦
              e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ) * y e := by
        intro r _
        calc
          ∑ c ∈ (hftCC r).elems,
              edgeWeight y (cutEdges G.edgeFinset (compSet r c))
              = ∑ c ∈ (hftCC r).elems,
                  ∑ e ∈ G.edgeFinset,
                    if e ∈ cutEdges G.edgeFinset (compSet r c) then y e else 0 := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [edgeWeight_eq_sum, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext e
                simp only [Finset.mem_filter, mem_cutEdges]
                tauto
          _ = ∑ e ∈ G.edgeFinset,
                ∑ c ∈ (hftCC r).elems,
                  if e ∈ cutEdges G.edgeFinset (compSet r c) then y e else 0 :=
                Finset.sum_comm
          _ = ∑ e ∈ G.edgeFinset,
                (((hftCC r).elems.filter fun c ↦
                  e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ) * y e := by
                refine Finset.sum_congr rfl fun e _ ↦ ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc
        _ = ∑ r ∈ Finset.range m, (t (r + 1) - t r) *
              ∑ e ∈ G.edgeFinset,
                (((hftCC r).elems.filter fun c ↦
                  e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ) * y e :=
            Finset.sum_congr rfl fun r hr ↦ by rw [hinner r hr]
        _ = ∑ r ∈ Finset.range m, ∑ e ∈ G.edgeFinset,
              ((t (r + 1) - t r) *
                (((hftCC r).elems.filter fun c ↦
                  e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ)) * y e := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ = ∑ e ∈ G.edgeFinset, ∑ r ∈ Finset.range m,
              ((t (r + 1) - t r) *
                (((hftCC r).elems.filter fun c ↦
                  e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ)) * y e :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun e _ ↦ (Finset.sum_mul _ _ _).symm
    have hdual_feas : ∀ e ∈ G.edgeFinset,
        ∑ r ∈ Finset.range m, (t (r + 1) - t r) *
          (((hftCC r).elems.filter fun c ↦
            e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ) ≤ 2 * w e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        let bad : Finset ℕ := (Finset.range m).filter fun r ↦ ¬ (prefixGraph L r).Reachable u v
        have hcount : ∀ r ∈ Finset.range m,
            (((hftCC r).elems.filter fun c ↦
              s(u, v) ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ) =
              if r ∈ bad then 2 else 0 := by
          intro r hr
          by_cases hreach : (prefixGraph L r).Reachable u v
          · have hnotbad : r ∉ bad := by simp [bad, hreach]
            simp only [hnotbad, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero]
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            have hcross := (mem_cutEdges.mp (Finset.mem_filter.mp hc).2).2
            rcases (crossesCut_mk_iff (compSet r c) u v).mp hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have heq : (prefixGraph L r).connectedComponentMk u =
                  (prefixGraph L r).connectedComponentMk v :=
                SimpleGraph.ConnectedComponent.sound hreach
              exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans
                (Finset.mem_filter.mp hu).2⟩)
            · have heq : (prefixGraph L r).connectedComponentMk u =
                  (prefixGraph L r).connectedComponentMk v :=
                SimpleGraph.ConnectedComponent.sound hreach
              exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans
                (Finset.mem_filter.mp hv).2⟩)
          · have hbad : r ∈ bad := Finset.mem_filter.mpr ⟨hr, hreach⟩
            simp only [hbad, ↓reduceIte]
            have hne_cc : (prefixGraph L r).connectedComponentMk u ≠
                (prefixGraph L r).connectedComponentMk v :=
              fun h ↦ hreach (SimpleGraph.ConnectedComponent.exact h)
            have hfilt : ((hftCC r).elems.filter fun c ↦
                s(u, v) ∈ cutEdges G.edgeFinset (compSet r c)) =
                {(prefixGraph L r).connectedComponentMk u,
                  (prefixGraph L r).connectedComponentMk v} := by
              ext c
              simp only [Finset.mem_filter, (hftCC r).complete, true_and, mem_cutEdges, he,
                crossesCut_mk_iff, compSet, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                · exact .inl h1.symm
                · exact .inr h2.symm
              · rintro (rfl | rfl)
                · exact .inl ⟨rfl, hne_cc.symm⟩
                · exact .inr ⟨hne_cc, rfl⟩
            rw [hfilt, Finset.card_pair hne_cc]
            norm_num
        have hsum_bad :
            ∑ r ∈ Finset.range m, (t (r + 1) - t r) *
              (((hftCC r).elems.filter fun c ↦
                s(u, v) ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ) =
            2 * ∑ r ∈ bad, (t (r + 1) - t r) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [hcount r hr]
          by_cases hrb : r ∈ bad
          · have hnr : ¬ (prefixGraph L r).Reachable u v := (Finset.mem_filter.mp hrb).2
            simp [hrb, hnr, mul_comm]
          · have hnr : (prefixGraph L r).Reachable u v := by
              by_contra h
              exact hrb (Finset.mem_filter.mpr ⟨hr, h⟩)
            simp [hrb, hnr]
        rw [hsum_bad]
        rcases bad.eq_empty_or_nonempty with hbe | hbne
        · rw [hbe, Finset.sum_empty, mul_zero]
          have := hw s(u, v) he
          linarith
        · let r₀ := bad.max' hbne
          have hr₀_mem : r₀ ∈ bad := Finset.max'_mem bad hbne
          have hr₀_lt : r₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
          have hr₀_nr : ¬ (prefixGraph L r₀).Reachable u v := (Finset.mem_filter.mp hr₀_mem).2
          have hbad_sub : bad ⊆ Finset.range (r₀ + 1) := by
            intro r hr
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' bad r hr))
          have hsum_le : ∑ r ∈ bad, (t (r + 1) - t r) ≤ t (r₀ + 1) := by
            have h1 : ∑ r ∈ bad, (t (r + 1) - t r) ≤
                ∑ r ∈ Finset.range (r₀ + 1), (t (r + 1) - t r) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun r hr _ ↦
                sub_nonneg.mpr (ht_mono r (by have := Finset.mem_range.mp hr; omega))
            have htele := sum_range_sub t (r₀ + 1)
            linarith [h1, htele, ht0]
          have hcyc := hcycle r₀ hr₀_lt u v hadj hr₀_nr
          linarith
    calc
      ∑ e ∈ T.edgeFinset, w e
          ≤ ∑ e ∈ G.edgeFinset,
              (∑ r ∈ Finset.range m, (t (r + 1) - t r) *
                (((hftCC r).elems.filter fun c ↦
                  e ∈ cutEdges G.edgeFinset (compSet r c)).card : ℝ)) * y e := by
            rw [← hswap]
            exact hstep_lb
      _ ≤ ∑ e ∈ G.edgeFinset, (2 * w e) * y e :=
            Finset.sum_le_sum fun e he ↦
              mul_le_mul_of_nonneg_right (hdual_feas e he) (hy.1 e he)
      _ = 2 * ∑ e ∈ G.edgeFinset, w e * y e := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ by ring

end SpanningTreeCutLPIntegralityGap

section Theorem13

/-- Constructive polynomial-time `2`-approximation algorithm for `k`-tier FMGC (`thm:multi-use`,
`main.tex`, L128-130, L689-713) on `Fin n` using Kruskal's MST algorithm
(`Cslib.Algorithms.Lean.Kruskal.kruskalGraph`): computes a minimum `w`-weight spanning tree
`T'` for `w_e = q_i c_e` (`e ∈ S_i`) and sets `x_e = q_i` for `e ∈ T' ∩ S_i` and `0` otherwise
(returning `0` when `q₁ = 0`). -/
noncomputable def fmgcTwoApprox {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (c : Sym2 (Fin n) → ℝ) : Sym2 (Fin n) → ℕ := by
  classical
  exact
    if Q.req ⟨0, hk⟩ = 0 then fun _ ↦ 0
    else
      let w := fmgcScaledWeight T Q hk c
      let mst := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G w)
      fun e ↦ if e ∈ mst.edgeFinset then Q.req (T.tierIndex hk e) else 0

/-- **Theorem 1.3** (`thm:multi-use`, `main.tex`, L128-130, L689-713):
for any feasible `k`-tier FMGC instance `(G, c, 𝒯, 𝒬)` with non-negative costs `c ≥ 0` and
`k > 0`, `fmgcTwoApprox` returns a feasible integral solution `x` whose cost is at most
`2 · fmgcCost G c x*` for every feasible `k`-tier FMGC solution `x*`. -/
theorem fmgcTwoApprox_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    {c : Sym2 (Fin n) → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e)
    (hfeas : ∃ x0 : Sym2 (Fin n) → ℕ, IsFMGCFeasible T Q x0) :
    let x := fmgcTwoApprox hk T Q c
    IsFMGCFeasible T Q x ∧
      ∀ xStar : Sym2 (Fin n) → ℕ, IsFMGCFeasible T Q xStar →
        fmgcCost G c x ≤ 2 * fmgcCost G c xStar := by
  classical
  unfold fmgcTwoApprox
  split_ifs with hq0
  · refine ⟨fun R _ ↦ ⟨⟨0, hk⟩, by simp [hq0]⟩, fun xStar _ ↦ ?_⟩
    rw [fmgcCost_eq_sum, fmgcCost_eq_sum]
    simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero]
    have hnonneg : 0 ≤ ∑ e ∈ G.edgeFinset, c e * (xStar e : ℝ) :=
      Finset.sum_nonneg fun e he ↦ mul_nonneg (hc e he) (Nat.cast_nonneg _)
    linarith
  · have hqpos : 0 < Q.req ⟨0, hk⟩ := Nat.pos_of_ne_zero hq0
    rcases lt_or_ge n 2 with hn1 | hn2
    · set w := fmgcScaledWeight T Q hk c
      set mst := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G w)
      have hGempty : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
          have : 2 ≤ n := by
            have := Finset.card_le_univ ({u, v} : Finset (Fin n))
            rw [Finset.card_pair hne, Fintype.card_fin] at this
            exact this
          omega
      refine ⟨fun R hR ↦ ?_, fun xStar _ ↦ ?_⟩
      · have := (isNonTrivialCut_iff_card R).mp hR
        rw [Fintype.card_fin] at this
        omega
      · rw [fmgcCost_eq_sum, fmgcCost_eq_sum, hGempty]
        simp
    · have hconn : G.Connected := by
        obtain ⟨x0, hx0⟩ := hfeas
        have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨0, by omega⟩, fun v ↦ ?_⟩
        by_contra hnot
        let R : Finset (Fin n) := Finset.univ.filter fun u ↦ G.Reachable ⟨0, by omega⟩ u
        have hRnt : IsNonTrivialCut R := by
          refine ⟨⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩, ?_⟩
          intro huniv
          exact hnot (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v)).2
        obtain ⟨i, hi⟩ := hx0 R hRnt
        have hcut_empty : tierCutEdges T G.edgeFinset R i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have hecut : e ∈ cutEdges G.edgeFinset R :=
            (Finset.mem_inter.mp (tierCutEdges_eq_cutEdges_inter T _ R i ▸ he)).1
          rcases mem_cutEdges.mp hecut with ⟨heG, hcross⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
            rcases (crossesCut_mk_iff R a b).mp hcross with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact hb (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
            · exact ha (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans hadj.symm.reachable⟩)
        rw [hcut_empty, Finset.sum_empty] at hi
        have hqi : 0 < Q.req i :=
          lt_of_lt_of_le hqpos (Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _))
        omega
      set w := fmgcScaledWeight T Q hk c
      set mst := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G w)
      have hMST : G.IsMST w mst :=
        Cslib.Algorithms.Lean.Kruskal.kruskalGraph_isMST hconn w
      let xOut : Sym2 (Fin n) → ℕ :=
        fun e ↦ if e ∈ mst.edgeFinset then Q.req (T.tierIndex hk e) else 0
      refine ⟨fun R hR ↦ ?_, fun xStar hxStar ↦ ?_⟩
      · obtain ⟨e, heOut⟩ := SimpleGraph.exists_isOutgoingEdge hMST.1.2.connected hR.1 hR.2
        have heG : e ∈ G.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hMST.1.1 heOut.mem_edgeSet)
        have heCut : e ∈ cutEdges G.edgeFinset R := by
          rw [cutEdges_eq_outgoingEdges, SimpleGraph.mem_outgoingEdges]
          exact heOut.mono hMST.1.1
        set i := T.tierIndex hk e
        have heTier : e ∈ T.tiers i := T.slice_subset_tiers i (T.mem_slice_tierIndex hk heG)
        have heIn : e ∈ tierCutEdges T G.edgeFinset R i := by
          rw [tierCutEdges_eq_cutEdges_inter]
          exact Finset.mem_inter.mpr ⟨heCut, heTier⟩
        refine ⟨i, ?_⟩
        calc
          Q.req i = xOut e := by simp [xOut, i, heOut.mem_edgeSet]
          _ ≤ ∑ e' ∈ tierCutEdges T G.edgeFinset R i, xOut e' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) heIn
      · have hcost_eq : fmgcCost G c xOut = SimpleGraph.edgeWeightSum mst w := by
          rw [fmgcCost_eq_sum, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
          have hsub : mst.edgeFinset ⊆ G.edgeFinset := fun e he ↦
            SimpleGraph.mem_edgeFinset.mpr
              (SimpleGraph.edgeSet_mono hMST.1.1 (SimpleGraph.mem_edgeFinset.mp he))
          calc
            ∑ e ∈ G.edgeFinset, c e * (xOut e : ℝ)
                = ∑ e ∈ G.edgeFinset, if e ∈ mst.edgeFinset then w e else 0 := by
                  refine Finset.sum_congr rfl fun e _ ↦ ?_
                  dsimp [xOut, w, fmgcScaledWeight]
                  split_ifs <;> ring
            _ = ∑ e ∈ G.edgeFinset.filter (· ∈ mst.edgeFinset), w e :=
                  (Finset.sum_filter _ _).symm
            _ = ∑ e ∈ mst.edgeFinset, w e := by
                  congr 1
                  ext e
                  simp only [Finset.mem_filter, and_iff_right_iff_imp]
                  exact fun h ↦ hsub h
        have hw_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e := fun e he ↦
          mul_nonneg (Nat.cast_nonneg _) (hc e he)
        have hrelIP : IsFMGCRelIPFeasible T Q xStar :=
          fmgc_rel_ip_feasible_of_fmgc_feasible hk T Q hqpos hxStar
        have hy_spec := fmgcToCutLP_spec hk T Q hqpos c (isFMGCRelIPFeasible_iff.mp hrelIP)
        have hgap := mst_weight_le_two_mul_cutLP hw_nonneg hMST hy_spec.1
        rw [hcost_eq]
        calc
          SimpleGraph.edgeWeightSum mst w
              ≤ 2 * fmgcRealCost G w (fmgcToCutLP T Q hk (fun e ↦ (xStar e : ℝ))) := hgap
          _ = 2 * fmgcRealCost G c (fun e ↦ (xStar e : ℝ)) := by rw [hy_spec.2]
          _ = 2 * fmgcCost G c xStar := rfl

end Theorem13

end Papers.arxiv_2608_28313
