module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interaction-Graph Neighborhoods, Support-Growth Maps, and Volume Estimates

This module formalizes the graph-theoretic core of
Mithilesh Kumar and Yusuf Tahir, *"Dealing with locality in QAOA"* (`arXiv:2606.14447`),
Sections 5 and Appendix A (`main.tex:594-613, 735-824, 1114-1220`).

All graph distances and diameters use Mathlib's extended-valued `SimpleGraph.edist` and
`SimpleGraph.ediam` in `ℕ∞` so that unreachable vertex pairs carry distance `⊤` rather than
totalized `0`.

## Main definitions

* `graphNeighborhood`: the `r`-neighborhood `N_r(S)` in a graph `H`.
* `graphBall`: the closed ball `B_H(u, r) = N_r({u})`.
* `oneStepExpand`: one-hop expansion `N_H(S)` along edges of `H`.
* `growthMap`: the commuting-`XX` one-layer growth map `Φ(S) = N_C(N_M(S))`.
* `scheduledGrowthMap`: the scheduled `XX+YY` one-layer growth map `Ψ_q(S) = N_C(N_M^q(S))`.

## Main results

* `graphNeighborhood_pair_eq_union`: `N_r({u, v}) = B(u, r) ∪ B(v, r)` (`main.tex:606`).
* `full_lightcone_criterion` (`main.tex:795-824`) and
  `full_lightcone_criterion_scheduled_xy` (`main.tex:735-767`).
* `growthMap_mono`, `subset_growthMap`, `graphNeighborhood_one_subset_growthMap`,
  `growthMap_subset_graphNeighborhood_two`, `graphNeighborhood_subset_iterate_growthMap`,
  `iterate_growthMap_subset_graphNeighborhood`, `iterate_growthMap_stabilizes`,
  `card_strictGrowthSteps_le`, `iterate_growthMap_diam_eq_univ` (`main.tex:1114-1137`).
* `card_graphBall_le_of_maxDegree`, `card_graphNeighborhood_le_of_maxDegree`,
  `boundedDegreeFactor_two`, `boundedDegreeFactor_ge_three` (`main.tex:1174-1220`).
-/

public section

noncomputable section

open Finset SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2606_14447

section WalkHelpers

variable {V : Type*}

/-- Walk-length characterization of `H.edist v u ≤ r`. -/
private theorem edist_le_nat_iff_exists_walk {H : SimpleGraph V} {u v : V} {r : ℕ} :
    H.edist v u ≤ (r : ℕ∞) ↔ ∃ w : H.Walk v u, w.length ≤ r := by
  constructor
  · intro h
    have hne : H.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) h
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    refine ⟨w, ?_⟩
    exact Nat.cast_le.1 (hw ▸ h)
  · rintro ⟨w, hw⟩
    exact (SimpleGraph.edist_le w).trans (Nat.cast_le.2 hw)

/-- Splitting a walk of length `≤ r₁ + r₂` at an intermediate vertex at distance `≤ r₁` and
`≤ r₂`. -/
private theorem exists_mid_of_walk_length_le_add {H : SimpleGraph V} {v u : V} {r₁ r₂ : ℕ}
    (w : H.Walk v u) (hw : w.length ≤ r₁ + r₂) :
    ∃ x : V, H.edist v x ≤ (r₁ : ℕ∞) ∧ H.edist x u ≤ (r₂ : ℕ∞) := by
  induction r₁ generalizing v with
  | zero =>
    refine ⟨v, by simp, ?_⟩
    exact edist_le_nat_iff_exists_walk.2 ⟨w, by simpa using hw⟩
  | succ k ih =>
    cases w with
    | nil =>
      exact ⟨u, by simp, by simp⟩
    | @cons _ z _ hadj w' =>
      have hw' : w'.length ≤ k + r₂ := by
        simp only [SimpleGraph.Walk.length_cons] at hw
        omega
      obtain ⟨x, hzx, hxu⟩ := ih w' hw'
      refine ⟨x, ?_, hxu⟩
      calc
        H.edist v x ≤ H.edist v z + H.edist z x := SimpleGraph.edist_triangle
        _ ≤ 1 + (k : ℕ∞) := add_le_add (by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]) hzx
        _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast; omega

end WalkHelpers

section Neighborhoods

variable {V : Type*} [Fintype V]

/-- The `r`-neighborhood `N_r^H(S) = {v ∈ V : edist_H(v, S) ≤ r}` of a subset `S ⊆ V` in a simple
graph `H` (Definition, `main.tex:594-608`). Uses `H.edist` in `ℕ∞` so unreachable vertices have
distance `⊤`. -/
def graphNeighborhood (H : SimpleGraph V) (r : ℕ) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ u ∈ S, H.edist v u ≤ (r : ℕ∞)

/-- The closed ball `B_H(u, r) = N_r^H({u})` around a single vertex `u` (`main.tex:606`). -/
def graphBall (H : SimpleGraph V) (u : V) (r : ℕ) : Finset V :=
  graphNeighborhood H r {u}

/-- Membership characterization for `graphNeighborhood`. -/
theorem mem_graphNeighborhood {H : SimpleGraph V} {r : ℕ} {S : Finset V} {v : V} :
    v ∈ graphNeighborhood H r S ↔ ∃ u ∈ S, H.edist v u ≤ (r : ℕ∞) := by
  classical
  simp [graphNeighborhood]

/-- Membership characterization for `graphBall`. -/
theorem mem_graphBall {H : SimpleGraph V} {u v : V} {r : ℕ} :
    v ∈ graphBall H u r ↔ H.edist v u ≤ (r : ℕ∞) := by
  simp [graphBall, mem_graphNeighborhood]

/-- Symmetry of ball membership: `v ∈ B_H(u, r) ↔ u ∈ B_H(v, r)`. -/
theorem mem_graphBall_comm {H : SimpleGraph V} {u v : V} {r : ℕ} :
    v ∈ graphBall H u r ↔ u ∈ graphBall H v r := by
  simp [mem_graphBall, SimpleGraph.edist_comm]

/-- `N_r(S)` is the union of radius-`r` balls centered at vertices of `S`. -/
theorem graphNeighborhood_eq_biUnion_graphBall [DecidableEq V] (H : SimpleGraph V) (r : ℕ)
    (S : Finset V) :
    graphNeighborhood H r S = S.biUnion fun u ↦ graphBall H u r := by
  ext v
  simp [mem_graphNeighborhood, mem_graphBall]

/-- Pair neighborhood identity: `N_r({u, v}) = B(u, r) ∪ B(v, r)` (`main.tex:606`). -/
theorem graphNeighborhood_pair_eq_union [DecidableEq V] (H : SimpleGraph V) (r : ℕ) (u v : V) :
    graphNeighborhood H r {u, v} = graphBall H u r ∪ graphBall H v r := by
  ext w
  simp [mem_graphNeighborhood, mem_graphBall]

/-- The `0`-neighborhood of `S` is `S` itself. -/
@[simp]
theorem graphNeighborhood_zero (H : SimpleGraph V) (S : Finset V) :
    graphNeighborhood H 0 S = S := by
  ext v
  simp only [mem_graphNeighborhood, Nat.cast_zero, nonpos_iff_eq_zero,
    SimpleGraph.edist_eq_zero_iff]
  exact ⟨fun ⟨u, hu, hvu⟩ ↦ hvu ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- `S ⊆ N_r(S)` for every `r`. -/
theorem subset_graphNeighborhood (H : SimpleGraph V) (r : ℕ) (S : Finset V) :
    S ⊆ graphNeighborhood H r S := fun v hv ↦
  mem_graphNeighborhood.2 ⟨v, hv, by simp⟩

/-- `graphNeighborhood` is monotone in the subset `S`. -/
@[gcongr]
theorem graphNeighborhood_mono_subset (H : SimpleGraph V) (r : ℕ) {S T : Finset V}
    (hST : S ⊆ T) : graphNeighborhood H r S ⊆ graphNeighborhood H r T := by
  intro v hv
  obtain ⟨u, hu, hd⟩ := mem_graphNeighborhood.1 hv
  exact mem_graphNeighborhood.2 ⟨u, hST hu, hd⟩

/-- `graphNeighborhood` is monotone in the radius `r`. -/
@[gcongr]
theorem graphNeighborhood_mono_radius (H : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (S : Finset V) : graphNeighborhood H r₁ S ⊆ graphNeighborhood H r₂ S := by
  intro v hv
  obtain ⟨u, hu, hd⟩ := mem_graphNeighborhood.1 hv
  exact mem_graphNeighborhood.2 ⟨u, hu, hd.trans (Nat.cast_le.2 hr)⟩

/-- `graphNeighborhood` is monotone in the graph `H`. -/
@[gcongr]
theorem graphNeighborhood_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (r : ℕ)
    (S : Finset V) : graphNeighborhood G r S ⊆ graphNeighborhood H r S := by
  intro v hv
  obtain ⟨u, hu, hd⟩ := mem_graphNeighborhood.1 hv
  exact mem_graphNeighborhood.2 ⟨u, hu, (SimpleGraph.edist_anti hGH).trans hd⟩

/-- Composition law for neighborhoods: `N_{r₁}(N_{r₂}(S)) = N_{r₁ + r₂}(S)`. -/
theorem graphNeighborhood_add (H : SimpleGraph V) (r₁ r₂ : ℕ) (S : Finset V) :
    graphNeighborhood H r₁ (graphNeighborhood H r₂ S) = graphNeighborhood H (r₁ + r₂) S := by
  ext v
  simp only [mem_graphNeighborhood]
  constructor
  · rintro ⟨x, ⟨u, hu, hxu⟩, hvx⟩
    refine ⟨u, hu, ?_⟩
    calc
      H.edist v u ≤ H.edist v x + H.edist x u := SimpleGraph.edist_triangle
      _ ≤ (r₁ : ℕ∞) + (r₂ : ℕ∞) := add_le_add hvx hxu
      _ = ((r₁ + r₂ : ℕ) : ℕ∞) := by norm_cast
  · rintro ⟨u, hu, hvu⟩
    obtain ⟨w, hw⟩ := edist_le_nat_iff_exists_walk.1 hvu
    obtain ⟨x, hvx, hxu⟩ := exists_mid_of_walk_length_le_add w hw
    exact ⟨x, ⟨u, hu, hxu⟩, hvx⟩

/-- If `edist(u, v) > r` for all `u ∈ S, v ∈ T`, then `T` is disjoint from `N_r(S)`. -/
theorem disjoint_of_forall_edist_gt {H : SimpleGraph V} {r : ℕ} {S T : Finset V}
    (h : ∀ u ∈ S, ∀ v ∈ T, (r : ℕ∞) < H.edist u v) :
    Disjoint T (graphNeighborhood H r S) := by
  rw [Finset.disjoint_left]
  intro v hvT hvN
  obtain ⟨u, huS, hvu⟩ := mem_graphNeighborhood.1 hvN
  have hlt := h u huS v hvT
  rw [SimpleGraph.edist_comm] at hlt
  exact not_lt_of_ge hvu hlt

/-- If `edist(u, v) > r₁ + r₂` for all `u ∈ S, v ∈ T`, then `N_{r₁}(S)` and `N_{r₂}(T)` are
disjoint (used in the connected-correlation obstruction, `main.tex:1260-1278`). -/
theorem disjoint_graphNeighborhood_of_forall_edist_gt {H : SimpleGraph V} {r₁ r₂ : ℕ}
    {S T : Finset V} (h : ∀ u ∈ S, ∀ v ∈ T, ((r₁ + r₂ : ℕ) : ℕ∞) < H.edist u v) :
    Disjoint (graphNeighborhood H r₁ S) (graphNeighborhood H r₂ T) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨u, huS, hwu⟩ := mem_graphNeighborhood.1 hw₁
  obtain ⟨v, hvT, hwv⟩ := mem_graphNeighborhood.1 hw₂
  have htri : H.edist u v ≤ ((r₁ + r₂ : ℕ) : ℕ∞) := by
    calc
      H.edist u v ≤ H.edist u w + H.edist w v := SimpleGraph.edist_triangle
      _ = H.edist w u + H.edist w v := by rw [SimpleGraph.edist_comm (u := u) (v := w)]
      _ ≤ (r₁ : ℕ∞) + (r₂ : ℕ∞) := add_le_add hwu hwv
      _ = ((r₁ + r₂ : ℕ) : ℕ∞) := by norm_cast
  exact not_lt_of_ge htri (h u huS v hvT)

/-- Full-lightcone criterion at arbitrary radius `r`: if `H.ediam ≤ r` and `S` is nonempty, then
`N_r^H(S) = V`. -/
theorem graphNeighborhood_eq_univ_of_ediam_le {H : SimpleGraph V} {r : ℕ}
    (hdiam : H.ediam ≤ (r : ℕ∞)) {S : Finset V} (hS : S.Nonempty) :
    graphNeighborhood H r S = Finset.univ := by
  ext v
  simp only [mem_graphNeighborhood, Finset.mem_univ, iff_true]
  obtain ⟨s, hs⟩ := hS
  exact ⟨s, hs, SimpleGraph.edist_le_ediam.trans hdiam⟩

/-- **Corollary (Full-lightcone criterion)** (`main.tex:795-824`):
if `ediam(G_int) ≤ 2 * p`, then for every nonempty `S ⊆ V`, `N_{2p}^{int}(S) = V`. -/
theorem full_lightcone_criterion {G G_M : SimpleGraph V} {p : ℕ}
    (hdiam : (G ⊔ G_M).ediam ≤ ((2 * p : ℕ) : ℕ∞)) {S : Finset V} (hS : S.Nonempty) :
    graphNeighborhood (G ⊔ G_M) (2 * p) S = Finset.univ :=
  graphNeighborhood_eq_univ_of_ediam_le hdiam hS

/-- **Corollary (Full-lightcone criterion for scheduled `XX+YY`)** (`main.tex:735-767`):
if `ediam(G_int) ≤ (q + 1) * p`, then for every nonempty `S ⊆ V`, `N_{(q+1)p}^{int}(S) = V`. -/
theorem full_lightcone_criterion_scheduled_xy {G G_M : SimpleGraph V} {q p : ℕ}
    (hdiam : (G ⊔ G_M).ediam ≤ (((q + 1) * p : ℕ) : ℕ∞)) {S : Finset V} (hS : S.Nonempty) :
    graphNeighborhood (G ⊔ G_M) ((q + 1) * p) S = Finset.univ :=
  graphNeighborhood_eq_univ_of_ediam_le hdiam hS

end Neighborhoods

section GrowthMaps

variable {V : Type*} [Fintype V]

/-- One-step expansion `N_H(S) = S ∪ {v ∈ V : ∃ u ∈ S, H.Adj u v}` along edges of a graph `H`
(Definition, `main.tex:610-613`). -/
def oneStepExpand (H : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact S ∪ Finset.univ.filter fun v ↦ ∃ u ∈ S, H.Adj u v

/-- Membership characterization of `oneStepExpand`. -/
theorem mem_oneStepExpand {H : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ oneStepExpand H S ↔ v ∈ S ∨ ∃ u ∈ S, H.Adj u v := by
  classical
  simp [oneStepExpand]

/-- `oneStepExpand H S` coincides with the `1`-neighborhood `N_1^H(S)`. -/
theorem oneStepExpand_eq_graphNeighborhood_one (H : SimpleGraph V) (S : Finset V) :
    oneStepExpand H S = graphNeighborhood H 1 S := by
  ext v
  rw [mem_oneStepExpand, mem_graphNeighborhood]
  constructor
  · rintro (hv | ⟨u, hu, hadj⟩)
    · exact ⟨v, hv, by simp⟩
    · refine ⟨u, hu, ?_⟩
      rw [SimpleGraph.edist_comm, SimpleGraph.edist_eq_one_iff_adj.2 hadj]
      simp
  · rintro ⟨u, hu, hvu⟩
    have hcases : H.edist v u = 0 ∨ H.edist v u = 1 := by
      have hle : H.edist v u ≤ (1 : ℕ∞) := by simpa using hvu
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr heq
      · exact Or.inl (Order.lt_one_iff.1 hlt)
    rcases hcases with h0 | h1
    · left
      rw [SimpleGraph.edist_eq_zero_iff] at h0
      exact h0 ▸ hu
    · right
      exact ⟨u, hu, (SimpleGraph.edist_eq_one_iff_adj.1 h1).symm⟩

/-- `oneStepExpand` is inflationary: `S ⊆ oneStepExpand H S`. -/
theorem subset_oneStepExpand (H : SimpleGraph V) (S : Finset V) :
    S ⊆ oneStepExpand H S := fun _ hv ↦ mem_oneStepExpand.2 (Or.inl hv)

/-- `oneStepExpand` is monotone in `S`. -/
@[gcongr]
theorem oneStepExpand_mono (H : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) :
    oneStepExpand H S ⊆ oneStepExpand H T := by
  rw [oneStepExpand_eq_graphNeighborhood_one, oneStepExpand_eq_graphNeighborhood_one]
  exact graphNeighborhood_mono_subset H 1 hST

/-- `oneStepExpand` along the empty graph `⊥` is the identity. -/
theorem oneStepExpand_bot (S : Finset V) : oneStepExpand (⊥ : SimpleGraph V) S = S := by
  ext v
  simp [mem_oneStepExpand]

/-- Iterating `oneStepExpand H` `k` times yields `graphNeighborhood H k`. -/
theorem iterate_oneStepExpand_eq_graphNeighborhood (H : SimpleGraph V) (k : ℕ) (S : Finset V) :
    (oneStepExpand H)^[k] S = graphNeighborhood H k S := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, oneStepExpand_eq_graphNeighborhood_one,
      graphNeighborhood_add, add_comm]

/-- The commuting-`XX` one-layer growth map `Φ(S) = N_C(N_M(S))`
(Definition, `main.tex:610-613`). -/
def growthMap (G G_M : SimpleGraph V) (S : Finset V) : Finset V :=
  oneStepExpand G (oneStepExpand G_M S)

/-- The scheduled `XX+YY` one-layer growth map `Ψ_q(S) = N_C(N_M^q(S))` (`main.tex:678`). -/
def scheduledGrowthMap (G G_M : SimpleGraph V) (q : ℕ) (S : Finset V) : Finset V :=
  oneStepExpand G ((oneStepExpand G_M)^[q] S)

/-- When `q = 1`, `Ψ_1(S) = Φ(S)`. -/
@[simp]
theorem scheduledGrowthMap_one (G G_M : SimpleGraph V) (S : Finset V) :
    scheduledGrowthMap G G_M 1 S = growthMap G G_M S := by
  simp [scheduledGrowthMap, growthMap]

/-- **Proposition (Set-dynamics, monotonicity)** (`main.tex:1114-1118`): `Φ` is monotone. -/
@[gcongr]
theorem growthMap_mono (G G_M : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) :
    growthMap G G_M S ⊆ growthMap G G_M T :=
  oneStepExpand_mono G (oneStepExpand_mono G_M hST)

/-- **Proposition (Set-dynamics, inflationary)** (`main.tex:1114-1118`): `S ⊆ Φ(S)`. -/
theorem subset_growthMap (G G_M : SimpleGraph V) (S : Finset V) :
    S ⊆ growthMap G G_M S :=
  (subset_oneStepExpand G_M S).trans (subset_oneStepExpand G _)

/-- Expansion of `growthMap`. -/
theorem growthMap_eq (G G_M : SimpleGraph V) (S : Finset V) :
    growthMap G G_M S = oneStepExpand G (oneStepExpand G_M S) := by rfl

/-- Expansion of `scheduledGrowthMap`. -/
theorem scheduledGrowthMap_eq (G G_M : SimpleGraph V) (q : ℕ) (S : Finset V) :
    scheduledGrowthMap G G_M q S = oneStepExpand G ((oneStepExpand G_M)^[q] S) := by rfl

/-- `Ψ_q` is monotone in `S`. -/
@[gcongr]
theorem scheduledGrowthMap_mono (G G_M : SimpleGraph V) (q : ℕ) {S T : Finset V}
    (hST : S ⊆ T) : scheduledGrowthMap G G_M q S ⊆ scheduledGrowthMap G G_M q T := by
  unfold scheduledGrowthMap
  rw [iterate_oneStepExpand_eq_graphNeighborhood, iterate_oneStepExpand_eq_graphNeighborhood]
  exact oneStepExpand_mono G (graphNeighborhood_mono_subset G_M q hST)

/-- `Ψ_q` is inflationary: `S ⊆ Ψ_q(S)`. -/
theorem subset_scheduledGrowthMap (G G_M : SimpleGraph V) (q : ℕ) (S : Finset V) :
    S ⊆ scheduledGrowthMap G G_M q S := by
  unfold scheduledGrowthMap
  rw [iterate_oneStepExpand_eq_graphNeighborhood]
  exact (subset_graphNeighborhood G_M q S).trans (subset_oneStepExpand G _)

/-- Iterated `Φ` is monotone in the subset `S`. -/
theorem iterate_growthMap_mono_subset (G G_M : SimpleGraph V) (t : ℕ) {S T : Finset V}
    (hST : S ⊆ T) : (growthMap G G_M)^[t] S ⊆ (growthMap G G_M)^[t] T := by
  induction t with
  | zero => exact hST
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact growthMap_mono G G_M ih

/-- Iterated `Ψ_q` is monotone in the subset `S`. -/
theorem iterate_scheduledGrowthMap_mono_subset (G G_M : SimpleGraph V) (q t : ℕ) {S T : Finset V}
    (hST : S ⊆ T) :
    (scheduledGrowthMap G G_M q)^[t] S ⊆ (scheduledGrowthMap G G_M q)^[t] T := by
  induction t with
  | zero => exact hST
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact scheduledGrowthMap_mono G G_M q ih

/-- Iterated `Φ` is monotone in the iteration count `t`. -/
theorem iterate_growthMap_mono_step (G G_M : SimpleGraph V) (S : Finset V) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : (growthMap G G_M)^[t₁] S ⊆ (growthMap G G_M)^[t₂] S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (subset_growthMap G G_M _)

/-- Iterated `Ψ_q` is monotone in the iteration count `t`. -/
theorem iterate_scheduledGrowthMap_mono_step (G G_M : SimpleGraph V) (q : ℕ) (S : Finset V)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (scheduledGrowthMap G G_M q)^[t₁] S ⊆ (scheduledGrowthMap G G_M q)^[t₂] S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (subset_scheduledGrowthMap G G_M q _)

/-- One-step lower bound (`main.tex:1115`): `N_1^{int}(S) ⊆ Φ(S)`. -/
theorem graphNeighborhood_one_subset_growthMap (G G_M : SimpleGraph V) (S : Finset V) :
    graphNeighborhood (G ⊔ G_M) 1 S ⊆ growthMap G G_M S := by
  rw [← oneStepExpand_eq_graphNeighborhood_one]
  intro v hv
  rcases mem_oneStepExpand.1 hv with hvS | ⟨u, huS, hadj⟩
  · exact subset_growthMap G G_M S hvS
  · rcases hadj with hG | hGM
    · exact mem_oneStepExpand.2 (Or.inr ⟨u, subset_oneStepExpand G_M S huS, hG⟩)
    · exact subset_oneStepExpand G _ (mem_oneStepExpand.2 (Or.inr ⟨u, huS, hGM⟩))

/-- One-step upper bound (`main.tex:659, 1115`): `Φ(S) ⊆ N_2^{int}(S)`. -/
theorem growthMap_subset_graphNeighborhood_two (G G_M : SimpleGraph V) (S : Finset V) :
    growthMap G G_M S ⊆ graphNeighborhood (G ⊔ G_M) 2 S := by
  unfold growthMap
  rw [oneStepExpand_eq_graphNeighborhood_one, oneStepExpand_eq_graphNeighborhood_one]
  calc
    graphNeighborhood G 1 (graphNeighborhood G_M 1 S)
      ⊆ graphNeighborhood (G ⊔ G_M) 1 (graphNeighborhood (G ⊔ G_M) 1 S) := by
          exact (graphNeighborhood_mono_graph le_sup_left 1 _).trans
            (graphNeighborhood_mono_subset (G ⊔ G_M) 1
              (graphNeighborhood_mono_graph le_sup_right 1 S))
    _ = graphNeighborhood (G ⊔ G_M) 2 S := by
          rw [graphNeighborhood_add]

/-- Iterated lower bound (`main.tex:1115`): `N_t^{int}(S) ⊆ Φ^t(S)`. -/
theorem graphNeighborhood_subset_iterate_growthMap (G G_M : SimpleGraph V) (t : ℕ)
    (S : Finset V) :
    graphNeighborhood (G ⊔ G_M) t S ⊆ (growthMap G G_M)^[t] S := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_comm k 1, ← graphNeighborhood_add]
    exact (graphNeighborhood_mono_subset (G ⊔ G_M) 1 ih).trans
      (graphNeighborhood_one_subset_growthMap G G_M _)

/-- Iterated upper bound (`main.tex:659, 1115`): `Φ^t(S) ⊆ N_{2t}^{int}(S)`. -/
theorem iterate_growthMap_subset_graphNeighborhood (G G_M : SimpleGraph V) (t : ℕ)
    (S : Finset V) :
    (growthMap G G_M)^[t] S ⊆ graphNeighborhood (G ⊔ G_M) (2 * t) S := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      growthMap G G_M ((growthMap G G_M)^[k] S)
        ⊆ growthMap G G_M (graphNeighborhood (G ⊔ G_M) (2 * k) S) :=
          growthMap_mono G G_M ih
      _ ⊆ graphNeighborhood (G ⊔ G_M) 2 (graphNeighborhood (G ⊔ G_M) (2 * k) S) :=
          growthMap_subset_graphNeighborhood_two G G_M _
      _ = graphNeighborhood (G ⊔ G_M) (2 * (k + 1)) S := by
          rw [graphNeighborhood_add]
          congr 1
          ring

/-- One-step upper bound for scheduled `XX+YY` (`main.tex:706`): `Ψ_q(S) ⊆ N_{q+1}^{int}(S)`. -/
theorem scheduledGrowthMap_subset_graphNeighborhood (G G_M : SimpleGraph V) (q : ℕ)
    (S : Finset V) :
    scheduledGrowthMap G G_M q S ⊆ graphNeighborhood (G ⊔ G_M) (q + 1) S := by
  unfold scheduledGrowthMap
  rw [oneStepExpand_eq_graphNeighborhood_one, iterate_oneStepExpand_eq_graphNeighborhood]
  calc
    graphNeighborhood G 1 (graphNeighborhood G_M q S)
      ⊆ graphNeighborhood (G ⊔ G_M) 1 (graphNeighborhood (G ⊔ G_M) q S) := by
          exact (graphNeighborhood_mono_graph le_sup_left 1 _).trans
            (graphNeighborhood_mono_subset (G ⊔ G_M) 1
              (graphNeighborhood_mono_graph le_sup_right q S))
    _ = graphNeighborhood (G ⊔ G_M) (q + 1) S := by
          rw [graphNeighborhood_add, add_comm]

/-- Iterated upper bound for scheduled `XX+YY` (`main.tex:706`):
`Ψ_q^p(S) ⊆ N_{(q+1)p}^{int}(S)`. -/
theorem iterate_scheduledGrowthMap_subset_graphNeighborhood (G G_M : SimpleGraph V) (q p : ℕ)
    (S : Finset V) :
    (scheduledGrowthMap G G_M q)^[p] S ⊆ graphNeighborhood (G ⊔ G_M) ((q + 1) * p) S := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      scheduledGrowthMap G G_M q ((scheduledGrowthMap G G_M q)^[k] S)
        ⊆ scheduledGrowthMap G G_M q (graphNeighborhood (G ⊔ G_M) ((q + 1) * k) S) :=
          scheduledGrowthMap_mono G G_M q ih
      _ ⊆ graphNeighborhood (G ⊔ G_M) (q + 1) (graphNeighborhood (G ⊔ G_M) ((q + 1) * k) S) :=
          scheduledGrowthMap_subset_graphNeighborhood G G_M q _
      _ = graphNeighborhood (G ⊔ G_M) ((q + 1) * (k + 1)) S := by
          rw [graphNeighborhood_add]
          congr 1
          ring

/-- Once `Φ^{t+1}(S) = Φ^t(S)`, all subsequent iterates remain equal to `Φ^t(S)`. -/
theorem iterate_growthMap_eq_of_fixed (G G_M : SimpleGraph V) (S : Finset V) {t : ℕ}
    (hfix : (growthMap G G_M)^[t + 1] S = (growthMap G G_M)^[t] S) :
    ∀ k : ℕ, (growthMap G G_M)^[t + k] S = (growthMap G G_M)^[t] S := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    simpa [Function.iterate_succ_apply'] using hfix

/-- **Proposition (Set-dynamics, stabilization)** (`main.tex:1116, 1133`):
the increasing chain `S ⊆ Φ(S) ⊆ Φ^2(S) ⊆ ...` stabilizes after at most `|V| - |S|` steps. -/
theorem iterate_growthMap_stabilizes (G G_M : SimpleGraph V) (S : Finset V) :
    ∀ t ≥ Fintype.card V - S.card,
      (growthMap G G_M)^[t] S = (growthMap G G_M)^[Fintype.card V - S.card] S := by
  set m := Fintype.card V - S.card
  suffices hfix : (growthMap G G_M)^[m + 1] S = (growthMap G G_M)^[m] S by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact iterate_growthMap_eq_of_fixed G G_M S hfix k
  by_contra hne
  have hstrict : ∀ k ≤ m, ((growthMap G G_M)^[k] S).card + 1 ≤
      ((growthMap G G_M)^[k + 1] S).card := by
    intro k hk
    have hneq_k : (growthMap G G_M)^[k + 1] S ≠ (growthMap G G_M)^[k] S := by
      intro heq
      have h1 := iterate_growthMap_eq_of_fixed G G_M S heq (m - k)
      have h2 := iterate_growthMap_eq_of_fixed G G_M S heq (m - k + 1)
      have hm1 : k + (m - k) = m := Nat.add_sub_cancel' hk
      have hm2 : k + (m - k + 1) = m + 1 := by omega
      rw [hm1] at h1
      rw [hm2] at h2
      exact hne (h2.trans h1.symm)
    have hsub : (growthMap G G_M)^[k] S ⊆ (growthMap G G_M)^[k + 1] S :=
      iterate_growthMap_mono_step G G_M S (Nat.le_succ k)
    have hssub : (growthMap G G_M)^[k] S ⊂ (growthMap G G_M)^[k + 1] S :=
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq_k.symm⟩
    exact Finset.card_lt_card hssub
  have hcard : ∀ k ≤ m + 1, S.card + k ≤ ((growthMap G G_M)^[k] S).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
      have hr : r ≤ m := by omega
      have h1 := ih (by omega)
      have h2 := hstrict r hr
      omega
  have hbot := hcard (m + 1) (le_refl _)
  have htop : ((growthMap G G_M)^[m + 1] S).card ≤ Fintype.card V := Finset.card_le_univ _
  have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-- The set of strict growth steps `{t < |V| - |S| : Φ^t(S) ⊂ Φ^{t+1}(S)}`. -/
def strictGrowthSteps (G G_M : SimpleGraph V) (S : Finset V) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V - S.card)).filter
    fun t ↦ (growthMap G G_M)^[t] S ⊂ (growthMap G G_M)^[t + 1] S

/-- Every strict growth step occurs strictly before `|V| - |S|`, and there are at most `|V| - |S|`
strict growth steps (`main.tex:1116, 1133`). -/
theorem card_strictGrowthSteps_le (G G_M : SimpleGraph V) (S : Finset V) :
    (∀ t ≥ Fintype.card V - S.card,
      ¬ ((growthMap G G_M)^[t] S ⊂ (growthMap G G_M)^[t + 1] S)) ∧
    (strictGrowthSteps G G_M S).card ≤ Fintype.card V - S.card := by
  classical
  refine ⟨?_, ?_⟩
  · intro t ht hssub
    have h1 := iterate_growthMap_stabilizes G G_M S t ht
    have h2 := iterate_growthMap_stabilizes G G_M S (t + 1) (by omega)
    exact hssub.ne (h1.trans h2.symm)
  · unfold strictGrowthSteps
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- **Proposition (Set-dynamics, connected full coverage)** (`main.tex:1116, 1135`):
if `G_int = G ⊔ G_M` is connected and `S` is nonempty, then `Φ^{diam(G_int)}(S) = V`. -/
theorem iterate_growthMap_diam_eq_univ {G G_M : SimpleGraph V}
    (hconn : (G ⊔ G_M).Connected) {S : Finset V} (hS : S.Nonempty) :
    (growthMap G G_M)^[(G ⊔ G_M).diam] S = Finset.univ := by
  have : Nonempty V := ⟨hS.choose⟩
  have hne_top : (G ⊔ G_M).ediam ≠ ⊤ :=
    (SimpleGraph.connected_iff_ediam_ne_top).1 hconn
  have hdiam_eq : (G ⊔ G_M).ediam = ((G ⊔ G_M).diam : ℕ∞) := by
    rw [SimpleGraph.diam, ENat.natCast_toNat hne_top]
  have huniv : graphNeighborhood (G ⊔ G_M) (G ⊔ G_M).diam S = Finset.univ :=
    graphNeighborhood_eq_univ_of_ediam_le (le_of_eq hdiam_eq) hS
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  rw [← huniv]
  exact graphNeighborhood_subset_iterate_growthMap G G_M (G ⊔ G_M).diam S

end GrowthMaps

section BoundedDegreeVolume

variable {V : Type*} [Fintype V]

/-- The sphere `S_H(u, k) = {v ∈ V : edist_H(u, v) = k}` of vertices at distance `k` from `u`. -/
private def graphSphere (H : SimpleGraph V) (u : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ H.edist u v = (k : ℕ∞)

private theorem mem_graphSphere {H : SimpleGraph V} {u v : V} {k : ℕ} :
    v ∈ graphSphere H u k ↔ H.edist u v = (k : ℕ∞) := by
  classical
  simp [graphSphere]

private theorem card_graphSphere_zero (H : SimpleGraph V) (u : V) :
    (graphSphere H u 0).card = 1 := by
  have heq : graphSphere H u 0 = {u} := by
    ext v
    rw [mem_graphSphere, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton,
      eq_comm]
  rw [heq, Finset.card_singleton]

private theorem card_graphSphere_one_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (u : V) {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) :
    (graphSphere H u 1).card ≤ Δ := by
  have hsub : graphSphere H u 1 ⊆ H.neighborFinset u := by
    intro v hv
    rw [mem_graphSphere] at hv
    rw [SimpleGraph.mem_neighborFinset]
    exact SimpleGraph.edist_eq_one_iff_adj.1 (by simpa using hv)
  exact (Finset.card_le_card hsub).trans
    (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hΔ u)

private theorem exists_pred_in_graphSphere {H : SimpleGraph V} {u v : V} {k : ℕ}
    (hv : v ∈ graphSphere H u (k + 1)) :
    ∃ w ∈ graphSphere H u k, H.Adj w v := by
  rw [mem_graphSphere] at hv
  have hne : H.edist u v ≠ ⊤ := by rw [hv]; exact ENat.natCast_ne_top (k + 1)
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hlen : p.length = k + 1 := by
    have : (p.length : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := hp.trans hv
    exact Nat.cast_injective this
  have hrev_len : p.reverse.length = k + 1 := by simp [hlen]
  cases hrev : p.reverse with
  | nil => simp [hrev] at hrev_len
  | @cons _ w _ hadj q =>
    have hq_len : q.length = k := by
      simp [hrev] at hrev_len
      omega
    refine ⟨w, ?_, hadj.symm⟩
    rw [mem_graphSphere]
    have hle : H.edist u w ≤ (k : ℕ∞) := by
      rw [SimpleGraph.edist_comm]
      exact (SimpleGraph.edist_le q).trans (by rw [hq_len])
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ H.edist u w + 1 := by
      calc
        ((k + 1 : ℕ) : ℕ∞) = H.edist u v := hv.symm
        _ ≤ H.edist u w + H.edist w v := SimpleGraph.edist_triangle
        _ = H.edist u w + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj.symm]
    have hne_top : H.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hne_top
    rw [← hd] at hle hge ⊢
    norm_cast at hle hge ⊢
    omega

private theorem card_graphSphere_succ_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (u : V) {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (k : ℕ) :
    (graphSphere H u (k + 2)).card ≤ (Δ - 1) * (graphSphere H u (k + 1)).card := by
  classical
  have hsub : graphSphere H u (k + 2) ⊆
      (graphSphere H u (k + 1)).biUnion fun w ↦
        (H.neighborFinset w).filter fun v ↦ v ∈ graphSphere H u (k + 2) := by
    intro v hv
    obtain ⟨w, hw, hadj⟩ := exists_pred_in_graphSphere hv
    exact Finset.mem_biUnion.2
      ⟨w, hw, Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset ..).2 hadj, hv⟩⟩
  have hcard_each : ∀ w ∈ graphSphere H u (k + 1),
      ((H.neighborFinset w).filter fun v ↦ v ∈ graphSphere H u (k + 2)).card ≤ Δ - 1 := by
    intro w hw
    obtain ⟨p, hp, hadj_p⟩ := exists_pred_in_graphSphere hw
    have hp_mem : p ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset ..).2 hadj_p.symm
    have hp_not : p ∉ (H.neighborFinset w).filter fun v ↦ v ∈ graphSphere H u (k + 2) := by
      intro hmem
      have h1 : H.edist u p = (k : ℕ∞) := mem_graphSphere.1 hp
      have h2 : H.edist u p = ((k + 2 : ℕ) : ℕ∞) :=
        mem_graphSphere.1 (Finset.mem_filter.1 hmem).2
      have : k = k + 2 := Nat.cast_injective (h1.symm.trans h2)
      omega
    have hsub_erase :
        ((H.neighborFinset w).filter fun v ↦ v ∈ graphSphere H u (k + 2)) ⊆
          (H.neighborFinset w).erase p := by
      intro v hv
      refine Finset.mem_erase.2 ⟨?_, (Finset.mem_filter.1 hv).1⟩
      intro hvp
      exact hp_not (hvp ▸ hv)
    calc
      ((H.neighborFinset w).filter fun v ↦ v ∈ graphSphere H u (k + 2)).card
        ≤ ((H.neighborFinset w).erase p).card := Finset.card_le_card hsub_erase
      _ = (H.neighborFinset w).card - 1 := Finset.card_erase_of_mem hp_mem
      _ = H.degree w - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ Δ - 1 := Nat.sub_le_sub_right (hΔ w) 1
  calc
    (graphSphere H u (k + 2)).card
      ≤ ((graphSphere H u (k + 1)).biUnion fun w ↦
          (H.neighborFinset w).filter fun v ↦ v ∈ graphSphere H u (k + 2)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ w ∈ graphSphere H u (k + 1),
          ((H.neighborFinset w).filter fun v ↦ v ∈ graphSphere H u (k + 2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ graphSphere H u (k + 1), (Δ - 1) := Finset.sum_le_sum hcard_each
    _ = (Δ - 1) * (graphSphere H u (k + 1)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem card_graphSphere_pos_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (u : V) {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (r : ℕ) :
    (graphSphere H u (r + 1)).card ≤ Δ * (Δ - 1) ^ r := by
  induction r with
  | zero =>
    simpa using card_graphSphere_one_le H u hΔ
  | succ k ih =>
    calc
      (graphSphere H u (k + 2)).card
        ≤ (Δ - 1) * (graphSphere H u (k + 1)).card := card_graphSphere_succ_le H u hΔ k
      _ ≤ (Δ - 1) * (Δ * (Δ - 1) ^ k) := Nat.mul_le_mul_left _ ih
      _ = Δ * (Δ - 1) ^ (k + 1) := by ring

/-- Bounded-degree ball-volume estimate (`main.tex:1206-1210`):
if every vertex of `H` has degree at most `Δ`, then
`|B_H(u, R)| ≤ 1 + Δ * ∑_{r=0}^{R-1} (Δ - 1)^r`. -/
theorem card_graphBall_le_of_maxDegree (H : SimpleGraph V) [DecidableRel H.Adj]
    {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (u : V) (R : ℕ) :
    (graphBall H u R).card ≤ 1 + Δ * ∑ r ∈ Finset.range R, (Δ - 1) ^ r := by
  classical
  have hdecomp : graphBall H u R = (Finset.range (R + 1)).biUnion (graphSphere H u) := by
    ext v
    simp only [mem_graphBall, Finset.mem_biUnion, Finset.mem_range, mem_graphSphere]
    constructor
    · intro hv
      rw [SimpleGraph.edist_comm] at hv
      have hne : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) hv
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      have hk_le : k ≤ R := Nat.cast_le.1 (hk ▸ hv)
      exact ⟨k, Nat.lt_succ_of_le hk_le, hk.symm⟩
    · rintro ⟨k, hk, hdist⟩
      rw [SimpleGraph.edist_comm, hdist]
      exact Nat.cast_le.2 (Nat.lt_succ_iff.1 hk)
  have hsum_split :
      ∑ k ∈ Finset.range (R + 1), (graphSphere H u k).card =
        (graphSphere H u 0).card + ∑ r ∈ Finset.range R, (graphSphere H u (r + 1)).card := by
    rw [Finset.sum_range_succ']
    omega
  calc
    (graphBall H u R).card
      = ((Finset.range (R + 1)).biUnion (graphSphere H u)).card := by rw [hdecomp]
    _ ≤ ∑ k ∈ Finset.range (R + 1), (graphSphere H u k).card := Finset.card_biUnion_le
    _ = 1 + ∑ r ∈ Finset.range R, (graphSphere H u (r + 1)).card := by
        rw [hsum_split, card_graphSphere_zero]
    _ ≤ 1 + ∑ r ∈ Finset.range R, Δ * (Δ - 1) ^ r := by
        exact Nat.add_le_add_left
          (Finset.sum_le_sum fun r _ ↦ card_graphSphere_pos_le H u hΔ r) 1
    _ = 1 + Δ * ∑ r ∈ Finset.range R, (Δ - 1) ^ r := by rw [← Finset.mul_sum]

/-- Bounded-degree neighborhood-volume estimate (`main.tex:1211-1218`):
`|N_R^H(S)| ≤ |S| * (1 + Δ * ∑_{r=0}^{R-1} (Δ - 1)^r)`. -/
theorem card_graphNeighborhood_le_of_maxDegree (H : SimpleGraph V) [DecidableRel H.Adj]
    {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (S : Finset V) (R : ℕ) :
    (graphNeighborhood H R S).card ≤
      S.card * (1 + Δ * ∑ r ∈ Finset.range R, (Δ - 1) ^ r) := by
  classical
  calc
    (graphNeighborhood H R S).card
      = (S.biUnion fun u ↦ graphBall H u R).card := by rw [graphNeighborhood_eq_biUnion_graphBall]
    _ ≤ ∑ u ∈ S, (graphBall H u R).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, (1 + Δ * ∑ r ∈ Finset.range R, (Δ - 1) ^ r) :=
        Finset.sum_le_sum fun u _ ↦ card_graphBall_le_of_maxDegree H hΔ u R
    _ = S.card * (1 + Δ * ∑ r ∈ Finset.range R, (Δ - 1) ^ r) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Closed form of the bounded-degree factor when `Δ = 2` (`main.tex:1186-1190`). -/
theorem boundedDegreeFactor_two (R : ℕ) :
    1 + 2 * ∑ r ∈ Finset.range R, (2 - 1) ^ r = 1 + 2 * R := by
  simp

/-- Exact geometric-sum identity for `Δ ≥ 3` in `ℕ` (`main.tex:1194-1201`). -/
theorem geomSum_mul_sub_two {Δ : ℕ} (hΔ : 3 ≤ Δ) (R : ℕ) :
    (Δ - 2) * ∑ r ∈ Finset.range R, (Δ - 1) ^ r = (Δ - 1) ^ R - 1 := by
  have h1 : Δ - 2 = (Δ - 1) - 1 := by omega
  have h2 : 1 ≤ Δ - 1 := by omega
  rw [h1]
  induction R with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ (Δ - 1) ^ k := Nat.one_le_pow k (Δ - 1) (by omega)
    zify [h2, hpow, Nat.one_le_pow (k + 1) (Δ - 1) (by omega)]
    ring

/-- Exact closed form of the bounded-degree factor when `Δ ≥ 3` (`main.tex:1194-1201`). -/
theorem boundedDegreeFactor_ge_three {Δ : ℕ} (hΔ : 3 ≤ Δ) (R : ℕ) :
    1 + Δ * ∑ r ∈ Finset.range R, (Δ - 1) ^ r =
      1 + Δ * (((Δ - 1) ^ R - 1) / (Δ - 2)) := by
  have hpos : 0 < Δ - 2 := by omega
  rw [← geomSum_mul_sub_two hΔ R, Nat.mul_div_cancel_left _ hpos]

end BoundedDegreeVolume

end Papers.arxiv_2606_14447
