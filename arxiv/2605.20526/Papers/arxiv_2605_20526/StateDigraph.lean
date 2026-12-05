module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2605_20526.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Oriented ball states and the anchor-free state digraph `D(H)`

Formalization of Section 4.1–4.4 and the requirement-value equivalence of Section 4.5 of
Kleitos Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination*
(`arXiv:2605.20526`).

## Main definitions

* `OrientedState` (Definition 4.1): an oriented broadcast ball `σ = ((c_σ, r_σ), L_σ, R_σ)` whose
  residual sides `L_σ, R_σ` are the oriented connected components of `H[V \ B(c_σ, r_σ)]`
  (at most two components: radial, endpoint, or internal).
* `OrientedState.ball`, `OrientedState.leftFrontier`, `OrientedState.rightFrontier`,
  `OrientedState.IsSource`, `OrientedState.IsSink`, `OrientedState.IsRadial`.
* `stateDigraph` (`D(H)`): weighted directed graph on `OrientedState H` with arcs `(A1)`–`(A4)`.
* `IsSourceToSinkPath`, `statePathWeight`, `statePathBroadcast` (`f_P`).
* `reqValue` (`Req(v, p, C, w)`): maximum distance from `w` to `N(B(v, p)) ∩ C`.

## Main results

* `stateDigraph_containment` (`lem:containment`): every arc `σ → τ` satisfies `X_τ ⊆ R_σ` and
  `X_σ ⊆ L_τ`.
* `stateDigraph_leftSide_card_lt`, `stateDigraph_acyclic` (`lem:dag`): every arc `σ → τ`
  strictly increases `|L_σ|`, so `D(H)` is a DAG.
* `statePathBroadcast_sound` (`lem:soundness`): every source-to-sink path `P` yields an efficient
  dominating broadcast `f_P` with path domination graph and cost equal to the path weight.
* `exists_statePath_of_optimalPathBroadcast` (`lem:completeness`): every minimum-cost
  path-efficient dominating broadcast appears as a source-to-sink path of equal weight.
* `frontier_subset_closedBall_iff_reqValue_le`: `N(B(v, p)) ∩ C ⊆ B(w, q) ↔ Req(v, p, C, w) ≤ q`.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph

section OrientedStates

variable {V : Type*}

/-- **Definition 4.1 (State)**: An oriented broadcast ball `σ = ((center, radius), leftSide,
rightSide)` in `H`, with `1 ≤ radius ≤ rad(H)`, where `leftSide` and `rightSide` are disjoint
subsets partitioning `V \ B_H(center, radius)`, each nonempty side induces a connected subgraph,
and no edge of `H` joins `leftSide` to `rightSide`. This matches the exact three-case
construction: radial (`L = R = ∅`), endpoint (`L = ∅, R = C` or `L = C, R = ∅`), and internal
(`L = C₁, R = C₂` for the two residual components `C₁, C₂`). -/
@[ext] structure OrientedState (H : SimpleGraph V) where
  /-- Ball center `c_σ`. -/
  center : V
  /-- Ball radius `r_σ ∈ {1, ..., rad(H)}`. -/
  radius : ℕ
  /-- Left residual side `L_σ`. -/
  leftSide : Set V
  /-- Right residual side `R_σ`. -/
  rightSide : Set V
  /-- Positive broadcast power `1 ≤ r_σ`. -/
  radius_pos : 1 ≤ radius
  /-- Upper bound `r_σ ≤ rad(H)`. -/
  radius_le_graphRadius : radius ≤ graphRadius H
  /-- Left residual side is disjoint from `X_σ = B(c_σ, r_σ)`. -/
  disjoint_left_ball : Disjoint leftSide (closedBall H center radius)
  /-- Right residual side is disjoint from `X_σ = B(c_σ, r_σ)`. -/
  disjoint_right_ball : Disjoint rightSide (closedBall H center radius)
  /-- Left and right residual sides are disjoint. -/
  disjoint_left_right : Disjoint leftSide rightSide
  /-- `L_σ ∪ R_σ = V \ X_σ`. -/
  union_eq_compl : leftSide ∪ rightSide = (closedBall H center radius)ᶜ
  /-- If `L_σ` is nonempty, `H[L_σ]` is connected. -/
  connected_left : leftSide.Nonempty → (H.induce leftSide).Connected
  /-- If `R_σ` is nonempty, `H[R_σ]` is connected. -/
  connected_right : rightSide.Nonempty → (H.induce rightSide).Connected
  /-- No edge of `H` joins `L_σ` to `R_σ`. -/
  no_adj_left_right : ∀ x ∈ leftSide, ∀ y ∈ rightSide, ¬ H.Adj x y

namespace OrientedState

variable {H : SimpleGraph V}

/-- The closed ball `X_σ = B_H(c_σ, r_σ)` of a state `σ`. -/
def ball (σ : OrientedState H) : Set V :=
  closedBall H σ.center σ.radius

/-- Membership in `σ.ball`. -/
theorem mem_ball_iff (σ : OrientedState H) {x : V} :
    x ∈ σ.ball ↔ x ∈ closedBall H σ.center σ.radius :=
  Iff.rfl

/-- The center `c_σ` belongs to `X_σ`. -/
@[simp] theorem center_mem_ball (σ : OrientedState H) : σ.center ∈ σ.ball :=
  mem_closedBall_self H σ.center σ.radius

/-- The left frontier `F^L_σ = N(X_σ) ∩ L_σ`. -/
def leftFrontier (σ : OrientedState H) : Set V :=
  openNeighborhood H σ.ball ∩ σ.leftSide

/-- The right frontier `F^R_σ = N(X_σ) ∩ R_σ`. -/
def rightFrontier (σ : OrientedState H) : Set V :=
  openNeighborhood H σ.ball ∩ σ.rightSide

/-- Membership in `σ.leftFrontier`. -/
theorem mem_leftFrontier_iff (σ : OrientedState H) {x : V} :
    x ∈ σ.leftFrontier ↔ x ∈ openNeighborhood H σ.ball ∧ x ∈ σ.leftSide :=
  Iff.rfl

/-- Membership in `σ.rightFrontier`. -/
theorem mem_rightFrontier_iff (σ : OrientedState H) {x : V} :
    x ∈ σ.rightFrontier ↔ x ∈ openNeighborhood H σ.ball ∧ x ∈ σ.rightSide :=
  Iff.rfl

/-- A state is a source state iff `L_σ = ∅`. -/
def IsSource (σ : OrientedState H) : Prop :=
  σ.leftSide = ∅

/-- A state is a sink state iff `R_σ = ∅`. -/
def IsSink (σ : OrientedState H) : Prop :=
  σ.rightSide = ∅

/-- A state is radial iff both `L_σ = ∅` and `R_σ = ∅` (equivalently `X_σ = V`). -/
def IsRadial (σ : OrientedState H) : Prop :=
  σ.IsSource ∧ σ.IsSink

/-- Characterization of `IsSource`. -/
theorem isSource_iff (σ : OrientedState H) : σ.IsSource ↔ σ.leftSide = ∅ :=
  Iff.rfl

/-- Characterization of `IsSink`. -/
theorem isSink_iff (σ : OrientedState H) : σ.IsSink ↔ σ.rightSide = ∅ :=
  Iff.rfl

/-- Characterization of `IsRadial`. -/
theorem isRadial_iff (σ : OrientedState H) : σ.IsRadial ↔ σ.leftSide = ∅ ∧ σ.rightSide = ∅ :=
  Iff.rfl

/-- Every vertex belongs to `σ.ball`, `σ.leftSide`, or `σ.rightSide`. -/
theorem mem_ball_or_left_or_right (σ : OrientedState H) (x : V) :
    x ∈ σ.ball ∨ x ∈ σ.leftSide ∨ x ∈ σ.rightSide := by
  by_cases hx : x ∈ σ.ball
  · exact Or.inl hx
  · right
    have hx' : x ∈ (closedBall H σ.center σ.radius)ᶜ := hx
    rw [← σ.union_eq_compl] at hx'
    exact hx'

/-- Any vertex outside `σ.ball` belongs to `σ.leftSide` or `σ.rightSide`. -/
theorem mem_left_or_right_of_not_mem_ball (σ : OrientedState H) {x : V} (hx : x ∉ σ.ball) :
    x ∈ σ.leftSide ∨ x ∈ σ.rightSide := by
  have hx' : x ∈ (closedBall H σ.center σ.radius)ᶜ := hx
  rw [← σ.union_eq_compl] at hx'
  exact hx'

/-- If `σ` is radial, then `σ.ball = Set.univ`. -/
theorem ball_eq_univ_of_isRadial (σ : OrientedState H) (hr : σ.IsRadial) :
    σ.ball = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rcases σ.mem_ball_or_left_or_right x with hx | hx | hx
  · exact hx
  · rw [hr.1] at hx; exact False.elim hx
  · rw [hr.2] at hx; exact False.elim hx

/-- Any connected subset `S ⊆ V \ X_σ` that meets `σ.rightSide` is entirely contained in
`σ.rightSide` (i.e., `σ.rightSide` is a union of connected components of `H[V \ X_σ]`, in fact
a single component when nonempty). -/
theorem subset_rightSide_of_connected (σ : OrientedState H) {S : Set V}
    (hdisj : Disjoint S σ.ball) (hconn : (H.induce S).Connected)
    {c : V} (hcS : c ∈ S) (hcR : c ∈ σ.rightSide) :
    S ⊆ σ.rightSide := by
  intro x hx
  obtain ⟨w⟩ := hconn ⟨c, hcS⟩ ⟨x, hx⟩
  suffices ∀ {u v : S} (p : (H.induce S).Walk u v), u.1 ∈ σ.rightSide → v.1 ∈ σ.rightSide from
    this w hcR
  intro u v p
  induction p with
  | nil => exact id
  | @cons a b d hadj _ ih =>
    intro haR
    apply ih
    have hb_nb : b.1 ∉ σ.ball := Set.disjoint_left.mp hdisj b.2
    rcases σ.mem_left_or_right_of_not_mem_ball hb_nb with hbL | hbR
    · exact absurd hadj.symm (σ.no_adj_left_right b.1 hbL a.1 haR)
    · exact hbR

/-- Symmetric version of `subset_rightSide_of_connected` for `σ.leftSide`. -/
theorem subset_leftSide_of_connected (σ : OrientedState H) {S : Set V}
    (hdisj : Disjoint S σ.ball) (hconn : (H.induce S).Connected)
    {c : V} (hcS : c ∈ S) (hcL : c ∈ σ.leftSide) :
    S ⊆ σ.leftSide := by
  intro x hx
  obtain ⟨w⟩ := hconn ⟨c, hcS⟩ ⟨x, hx⟩
  suffices ∀ {u v : S} (p : (H.induce S).Walk u v), u.1 ∈ σ.leftSide → v.1 ∈ σ.leftSide from
    this w hcL
  intro u v p
  induction p with
  | nil => exact id
  | @cons a b d hadj _ ih =>
    intro haL
    apply ih
    have hb_nb : b.1 ∉ σ.ball := Set.disjoint_left.mp hdisj b.2
    rcases σ.mem_left_or_right_of_not_mem_ball hb_nb with hbL | hbR
    · exact hbL
    · exact absurd hadj (σ.no_adj_left_right a.1 haL b.1 hbR)

/-- Helper: given a connected graph `H`, if `A, B ⊆ V` both induce connected subgraphs and there
is an edge of `H` between `A` and `B`, then `H[A ∪ B]` is connected. -/
theorem connected_induce_union_of_adj {A B : Set V}
    (hA : (H.induce A).Connected) (hB : (H.induce B).Connected)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : H.Adj a b) :
    (H.induce (A ∪ B)).Connected := by
  have hliftA : ∀ u v : A,
      (H.induce (A ∪ B)).Reachable ⟨u.1, Or.inl u.2⟩ ⟨v.1, Or.inl v.2⟩ := fun u v =>
    (hA u v).map (H.induceHomOfLE Set.subset_union_left).toHom
  have hliftB : ∀ u v : B,
      (H.induce (A ∪ B)).Reachable ⟨u.1, Or.inr u.2⟩ ⟨v.1, Or.inr v.2⟩ := fun u v =>
    (hB u v).map (H.induceHomOfLE Set.subset_union_right).toHom
  have hbridge : (H.induce (A ∪ B)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩ :=
    SimpleGraph.Adj.reachable hab
  have hreach_a : ∀ z : (A ∪ B : Set V),
      (H.induce (A ∪ B)).Reachable ⟨a, Or.inl ha⟩ z := by
    rintro ⟨z, hz | hz⟩
    · exact hliftA ⟨a, ha⟩ ⟨z, hz⟩
    · exact hbridge.trans (hliftB ⟨b, hb⟩ ⟨z, hz⟩)
  exact
    { preconnected := fun x y => (hreach_a x).symm.trans (hreach_a y)
      nonempty := ⟨⟨a, Or.inl ha⟩⟩ }

/-- Helper: in a connected graph `H`, `σ.leftSide ∪ σ.ball` induces a connected subgraph. -/
theorem connected_induce_leftSide_union_ball (hH : H.Connected) (σ : OrientedState H) :
    (H.induce (σ.leftSide ∪ σ.ball)).Connected := by
  by_cases hL : σ.leftSide.Nonempty
  · obtain ⟨u, hu⟩ := hL
    obtain ⟨p⟩ := hH u σ.center
    -- First step leaving `σ.leftSide` along `p` must enter `σ.ball` (since no edge goes to `R_σ`).
    have hex : ∃ a ∈ σ.leftSide, ∃ b ∈ σ.ball, H.Adj a b := by
      have hc_notL : σ.center ∉ σ.leftSide :=
        Set.disjoint_right.mp σ.disjoint_left_ball σ.center_mem_ball
      have hcut : ∀ {x y : V} (q : H.Walk x y), x ∈ σ.leftSide → y ∉ σ.leftSide →
          ∃ a ∈ σ.leftSide, ∃ b ∉ σ.leftSide, H.Adj a b := by
        intro x y q
        induction q with
        | nil => intro hx hnx; exact absurd hx hnx
        | @cons s t d hadj _ ih =>
          intro hs hnd
          by_cases ht : t ∈ σ.leftSide
          · exact ih ht hnd
          · exact ⟨s, hs, t, ht, hadj⟩
      obtain ⟨a, ha, b, hnb, hab⟩ := hcut p hu hc_notL
      rcases σ.mem_ball_or_left_or_right b with hb | hb | hb
      · exact ⟨a, ha, b, hb, hab⟩
      · exact absurd hb hnb
      · exact absurd hab (σ.no_adj_left_right a ha b hb)
    obtain ⟨a, ha, b, hb, hab⟩ := hex
    exact connected_induce_union_of_adj (σ.connected_left ⟨u, hu⟩)
      (connected_induce_closedBall H σ.center σ.radius) ha hb hab
  · have hLe : σ.leftSide = ∅ := Set.not_nonempty_iff_eq_empty.mp hL
    rw [hLe, Set.empty_union]
    exact connected_induce_closedBall H σ.center σ.radius

/-- Symmetric version: in a connected graph `H`, `σ.rightSide ∪ σ.ball` induces a connected
subgraph. -/
theorem connected_induce_rightSide_union_ball (hH : H.Connected) (σ : OrientedState H) :
    (H.induce (σ.rightSide ∪ σ.ball)).Connected := by
  by_cases hR : σ.rightSide.Nonempty
  · obtain ⟨u, hu⟩ := hR
    obtain ⟨p⟩ := hH u σ.center
    have hex : ∃ a ∈ σ.rightSide, ∃ b ∈ σ.ball, H.Adj a b := by
      have hc_notR : σ.center ∉ σ.rightSide :=
        Set.disjoint_right.mp σ.disjoint_right_ball σ.center_mem_ball
      have hcut : ∀ {x y : V} (q : H.Walk x y), x ∈ σ.rightSide → y ∉ σ.rightSide →
          ∃ a ∈ σ.rightSide, ∃ b ∉ σ.rightSide, H.Adj a b := by
        intro x y q
        induction q with
        | nil => intro hx hnx; exact absurd hx hnx
        | @cons s t d hadj _ ih =>
          intro hs hnd
          by_cases ht : t ∈ σ.rightSide
          · exact ih ht hnd
          · exact ⟨s, hs, t, ht, hadj⟩
      obtain ⟨a, ha, b, hnb, hab⟩ := hcut p hu hc_notR
      rcases σ.mem_ball_or_left_or_right b with hb | hb | hb
      · exact ⟨a, ha, b, hb, hab⟩
      · exact absurd hab.symm (σ.no_adj_left_right b hb a ha)
      · exact absurd hb hnb
    obtain ⟨a, ha, b, hb, hab⟩ := hex
    exact connected_induce_union_of_adj (σ.connected_right ⟨u, hu⟩)
      (connected_induce_closedBall H σ.center σ.radius) ha hb hab
  · have hRe : σ.rightSide = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
    rw [hRe, Set.empty_union]
    exact connected_induce_closedBall H σ.center σ.radius

/-- Every state corresponds to one of the three cases in Definition 4.1: radial (`κ = 0`),
endpoint (`κ = 1`), or internal (`κ = 2`). -/
theorem residual_component_cases (σ : OrientedState H) :
    (σ.leftSide = ∅ ∧ σ.rightSide = ∅ ∧ (σ.ball)ᶜ = ∅) ∨
    ((σ.leftSide = ∅ ∧ σ.rightSide = (σ.ball)ᶜ ∧ σ.rightSide.Nonempty) ∨
      (σ.rightSide = ∅ ∧ σ.leftSide = (σ.ball)ᶜ ∧ σ.leftSide.Nonempty)) ∨
    (σ.leftSide.Nonempty ∧ σ.rightSide.Nonempty ∧
      Disjoint σ.leftSide σ.rightSide ∧ σ.leftSide ∪ σ.rightSide = (σ.ball)ᶜ) := by
  by_cases hL : σ.leftSide.Nonempty
  · by_cases hR : σ.rightSide.Nonempty
    · right; right
      exact ⟨hL, hR, σ.disjoint_left_right, σ.union_eq_compl⟩
    · right; left; right
      have hRe : σ.rightSide = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
      refine ⟨hRe, ?_, hL⟩
      have hu := σ.union_eq_compl
      rw [hRe, Set.union_empty] at hu
      exact hu
  · have hLe : σ.leftSide = ∅ := Set.not_nonempty_iff_eq_empty.mp hL
    by_cases hR : σ.rightSide.Nonempty
    · right; left; left
      refine ⟨hLe, ?_, hR⟩
      have hu := σ.union_eq_compl
      rw [hLe, Set.empty_union] at hu
      exact hu
    · left
      have hRe : σ.rightSide = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
      have hu := σ.union_eq_compl
      rw [hLe, hRe, Set.empty_union] at hu
      exact ⟨hLe, hRe, hu.symm⟩

end OrientedState

end OrientedStates

section StateDigraphCore

variable {V : Type*}

/-- **The state digraph `D(H)`** (Section 4.2, conditions `(A1)`–`(A4)`):
there is an arc `σ → τ` iff:
* `(A1)` `R_σ ≠ ∅` and `L_τ ≠ ∅`;
* `(A2)` `dist(c_σ, c_τ) = r_σ + r_τ + 1`;
* `(A3)` `c_τ ∈ R_σ` and `c_σ ∈ L_τ`;
* `(A4)` `F^R_σ ⊆ X_τ` and `F^L_τ ⊆ X_σ`. -/
def stateDigraph (H : SimpleGraph V) : Digraph (OrientedState H) where
  Adj σ τ :=
    (σ.rightSide.Nonempty ∧ τ.leftSide.Nonempty) ∧
    H.dist σ.center τ.center = σ.radius + τ.radius + 1 ∧
    (τ.center ∈ σ.rightSide ∧ σ.center ∈ τ.leftSide) ∧
    (σ.rightFrontier ⊆ τ.ball ∧ τ.leftFrontier ⊆ σ.ball)

/-- Characterization of arcs in `stateDigraph H`. -/
theorem stateDigraph_adj_iff {H : SimpleGraph V} {σ τ : OrientedState H} :
    (stateDigraph H).Adj σ τ ↔
      (σ.rightSide.Nonempty ∧ τ.leftSide.Nonempty) ∧
      H.dist σ.center τ.center = σ.radius + τ.radius + 1 ∧
      (τ.center ∈ σ.rightSide ∧ σ.center ∈ τ.leftSide) ∧
      (σ.rightFrontier ⊆ τ.ball ∧ τ.leftFrontier ⊆ σ.ball) :=
  Iff.rfl

/-- **Lemma 4.2 (`lem:containment`)**: If `σ → τ` is an arc of `D(H)`, then `X_τ ⊆ R_σ` and
`X_σ ⊆ L_τ`. -/
theorem stateDigraph_containment {H : SimpleGraph V} (hH : H.Connected)
    {σ τ : OrientedState H} (harc : (stateDigraph H).Adj σ τ) :
    τ.ball ⊆ σ.rightSide ∧ σ.ball ⊆ τ.leftSide := by
  obtain ⟨_, hdist, ⟨hcτ, hcσ⟩, _⟩ := stateDigraph_adj_iff.mp harc
  have hdisj : Disjoint σ.ball τ.ball := (disjoint_and_adj_of_dist_eq hH hdist).1
  refine ⟨?_, ?_⟩
  · exact σ.subset_rightSide_of_connected hdisj.symm
      (connected_induce_closedBall H τ.center τ.radius) τ.center_mem_ball hcτ
  · exact τ.subset_leftSide_of_connected hdisj
      (connected_induce_closedBall H σ.center σ.radius) σ.center_mem_ball hcσ

/-- Stronger containment from the proof of Lemma 4.3 (`lem:dag`): every arc `σ → τ` satisfies
`L_σ ∪ X_σ ⊆ L_τ`. -/
theorem stateDigraph_left_union_ball_subset {H : SimpleGraph V} (hH : H.Connected)
    {σ τ : OrientedState H} (harc : (stateDigraph H).Adj σ τ) :
    σ.leftSide ∪ σ.ball ⊆ τ.leftSide := by
  obtain ⟨hXτ, hXσ⟩ := stateDigraph_containment hH harc
  have hdisj : Disjoint (σ.leftSide ∪ σ.ball) τ.ball := by
    rw [Set.disjoint_union_left]
    exact ⟨σ.disjoint_left_right.mono_right hXτ,
      σ.disjoint_right_ball.symm.mono_right hXτ⟩
  exact τ.subset_leftSide_of_connected hdisj
    (σ.connected_induce_leftSide_union_ball hH) (Or.inr σ.center_mem_ball)
    (hXσ σ.center_mem_ball)

/-- Symmetric right-side containment: every arc `σ → τ` satisfies `R_τ ∪ X_τ ⊆ R_σ`. -/
theorem stateDigraph_right_union_ball_subset {H : SimpleGraph V} (hH : H.Connected)
    {σ τ : OrientedState H} (harc : (stateDigraph H).Adj σ τ) :
    τ.rightSide ∪ τ.ball ⊆ σ.rightSide := by
  obtain ⟨hXτ, hXσ⟩ := stateDigraph_containment hH harc
  have hdisj : Disjoint (τ.rightSide ∪ τ.ball) σ.ball := by
    rw [Set.disjoint_union_left]
    exact ⟨τ.disjoint_left_right.symm.mono_right hXσ,
      τ.disjoint_left_ball.symm.mono_right hXσ⟩
  exact σ.subset_rightSide_of_connected hdisj
    (τ.connected_induce_rightSide_union_ball hH) (Or.inr τ.center_mem_ball)
    (hXτ τ.center_mem_ball)

/-- **Lemma 4.3 (`lem:dag`, cardinality monotonicity)**: Every arc `σ → τ` in `D(H)` satisfies
`|L_σ| < |L_τ|`. -/
theorem stateDigraph_leftSide_card_lt [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    {σ τ : OrientedState H} (harc : (stateDigraph H).Adj σ τ) :
    Nat.card σ.leftSide < Nat.card τ.leftSide := by
  classical
  have := Fintype.ofFinite V
  have hsub := stateDigraph_left_union_ball_subset hH harc
  have hsub_fin : (Finset.univ.filter (· ∈ σ.leftSide)) ⊂
      (Finset.univ.filter (· ∈ τ.leftSide)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨σ.center, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsub (Or.inr σ.center_mem_ball)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Set.disjoint_right.mp σ.disjoint_left_ball σ.center_mem_ball
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hsub (Or.inl hz)
  have hlt := Finset.card_lt_card hsub_fin
  have hLσ : Nat.card σ.leftSide = (Finset.univ.filter (· ∈ σ.leftSide)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset (Finset.univ.filter (· ∈ σ.leftSide)) (fun x => by simp)
  have hLτ : Nat.card τ.leftSide = (Finset.univ.filter (· ∈ τ.leftSide)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset (Finset.univ.filter (· ∈ τ.leftSide)) (fun x => by simp)
  omega

/-- **Lemma 4.3 (`lem:dag`, acyclicity)**: The state digraph `D(H)` is acyclic (no state reaches
itself by a nonempty directed walk). -/
theorem stateDigraph_acyclic [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (σ : OrientedState H) : ¬ Relation.TransGen (stateDigraph H).Adj σ σ := by
  have hmono : ∀ {a b : OrientedState H},
      Relation.TransGen (stateDigraph H).Adj a b →
        Nat.card a.leftSide < Nat.card b.leftSide := by
    intro a b h
    induction h with
    | single hab => exact stateDigraph_leftSide_card_lt hH hab
    | tail _ hbc ih => exact lt_trans ih (stateDigraph_leftSide_card_lt hH hbc)
  intro hcyc
  exact lt_irrefl _ (hmono hcyc)

/-- A directed path `P = [σ₁, ..., σ_t]` in `D(H)` from a source state to a sink state. -/
structure IsSourceToSinkPath (H : SimpleGraph V) (P : List (OrientedState H)) : Prop where
  /-- The path has at least one state. -/
  nonempty : P ≠ []
  /-- Consecutive states are joined by arcs in `D(H)`. -/
  chain : P.IsChain (stateDigraph H).Adj
  /-- The first state is a source state (`L_{σ₁} = ∅`). -/
  head_isSource : (P.head nonempty).IsSource
  /-- The last state is a sink state (`R_{σ_t} = ∅`). -/
  last_isSink : (P.getLast nonempty).IsSink

/-- Total weight `∑_i r_{σ_i}` of a path of states in `D(H)`. -/
def statePathWeight {H : SimpleGraph V} (P : List (OrientedState H)) : ℕ :=
  (P.map OrientedState.radius).sum

/-- Broadcast `f_P` induced by a directed path `P` of states in `D(H)`: each center `c_{σ_i}`
receives `r_{σ_i}` (taking the maximum if a center appears more than once), and all other
vertices receive `0`. -/
def statePathBroadcast [DecidableEq V] {H : SimpleGraph V} (P : List (OrientedState H)) :
    V → ℕ :=
  fun v => (P.filter fun σ => σ.center = v).foldl (fun acc σ => max acc σ.radius) 0

/-- Helper: `foldl (fun acc σ => max acc σ.radius) init l` is `0` if `l = []` and `init = 0`,
and equals `σ.radius` if `l = [σ]` and `init = 0`. -/
private lemma foldl_max_eq_of_singleton {H : SimpleGraph V} (σ : OrientedState H) :
    ([σ].foldl (fun acc s => max acc s.radius) 0) = σ.radius := by
  simp

/-- Helper: `List.filter` on a list where at most one element satisfies the predicate. -/
private lemma filter_eq_singleton_of_unique {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      p (l[i]'hi) = true →
      (∀ (j : ℕ) (hj : j < l.length), p (l[j]'hj) = true → j = i) →
      l.filter p = [l[i]'hi]
  | [], i, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _, hp, huniq => by
    have hpa : p a = true := by simpa using hp
    have hrest : t.filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hpx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have heq := huniq (j + 1) (Nat.succ_lt_succ hj) (by simpa using hpx)
      omega
    simp [hpa, hrest]
  | a :: t, i + 1, hi, hp, huniq => by
    have hpa : p a = false := by
      cases h : p a with
      | false => rfl
      | true =>
        have heq := huniq 0 (Nat.zero_lt_succ _) (by simpa using h)
        omega
    have hrec := filter_eq_singleton_of_unique p t i (Nat.lt_of_succ_lt_succ hi)
      (by simpa using hp) (fun j hj hpx => by
        have heq := huniq (j + 1) (Nat.succ_lt_succ hj) (by simpa using hpx)
        omega)
    simpa [List.filter_cons, hpa] using hrec

/-- Helper: sum over `Fin l.length` of `f l[i]` equals `(l.map f).sum`. -/
private lemma sum_fin_getElem_eq_map_sum {α : Type*} (f : α → ℕ) :
    ∀ (l : List α), ∑ i : Fin l.length, f (l[i.1]'i.2) = (l.map f).sum
  | [] => by simp
  | a :: t => by
    change ∑ i : Fin (t.length + 1), f ((a :: t)[i.1]'i.2) = (List.map f (a :: t)).sum
    rw [Fin.sum_univ_succ]
    simp [sum_fin_getElem_eq_map_sum f t]

/-- Helper: indexwise containment along a chain in `stateDigraph H`:
for `i < j`, `X_i ⊆ L_j` and `X_j ⊆ R_i`. -/
private lemma chain_ball_containment {H : SimpleGraph V} (hH : H.Connected)
    {P : List (OrientedState H)} (hchain : P.IsChain (stateDigraph H).Adj) :
    ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length), i < j →
      (P[i]'hi).ball ⊆ (P[j]'hj).leftSide ∧ (P[j]'hj).ball ⊆ (P[i]'hi).rightSide := by
  intro i j hi hj hij
  have harc_step : ∀ (k : ℕ) (hk : k + 1 < P.length),
      (stateDigraph H).Adj (P[k]'(Nat.lt_of_succ_lt hk)) (P[k + 1]'hk) :=
    fun k hk => List.isChain_iff_getElem.mp hchain k hk
  -- First prove `X_i ⊆ L_j` by induction on `j` from `i + 1`.
  have hleft : ∀ (m : ℕ) (hm : i + 1 + m < P.length),
      (P[i]'hi).ball ⊆ (P[i + 1 + m]'hm).leftSide := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact (stateDigraph_containment hH (harc_step i hm)).2
    | succ m' ih =>
      intro hm
      have hprev := ih (Nat.lt_of_succ_lt hm)
      have hstep := stateDigraph_left_union_ball_subset hH (harc_step (i + 1 + m') hm)
      exact fun x hx => hstep (Or.inl (hprev hx))
  -- Symmetrically prove `X_j ⊆ R_i` by downward induction on `m = j - (i + 1)`.
  have hright : ∀ (m : ℕ) (hm : i + 1 + m < P.length),
      (P[i + 1 + m]'hm).ball ⊆ (P[i]'hi).rightSide := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact (stateDigraph_containment hH (harc_step i hm)).1
    | succ m' ih =>
      intro hm
      have hstep := stateDigraph_right_union_ball_subset hH (harc_step (i + 1 + m') hm)
      -- We show `X_{j} ⊆ R_{i + 1 + m'}` is connected and adjacent to `X_{i + 1 + m'}`...
      -- Easier: prove `R_{k+1} ∪ X_{k+1} ⊆ R_k` implies `R_j ∪ X_j ⊆ R_i` by induction!
      have hRsub : ∀ (d : ℕ) (hd : i + 1 + d < P.length),
          (P[i + 1 + d]'hd).rightSide ∪ (P[i + 1 + d]'hd).ball ⊆ (P[i]'hi).rightSide := by
        intro d
        induction d with
        | zero =>
          intro hd
          exact stateDigraph_right_union_ball_subset hH (harc_step i hd)
        | succ d' ihd =>
          intro hd
          have h1 := stateDigraph_right_union_ball_subset hH (harc_step (i + 1 + d') hd)
          have h2 := ihd (Nat.lt_of_succ_lt hd)
          exact fun x hx => h2 (Or.inl (h1 hx))
      exact fun x hx => hRsub (m' + 1) hm (Or.inr hx)
  have hm : i + 1 + (j - (i + 1)) = j := by omega
  have h1 := hleft (j - (i + 1)) (by omega)
  have h2 := hright (j - (i + 1)) (by omega)
  exact ⟨by simpa [hm] using h1, by simpa [hm] using h2⟩

/-- `statePathWeight` of the empty path is `0`. -/
@[simp] theorem statePathWeight_nil {H : SimpleGraph V} :
    statePathWeight ([] : List (OrientedState H)) = 0 := by
  simp [statePathWeight]

/-- `statePathWeight` of a singleton path `[σ]` is `σ.radius`. -/
@[simp] theorem statePathWeight_singleton {H : SimpleGraph V} (σ : OrientedState H) :
    statePathWeight [σ] = σ.radius := by
  simp [statePathWeight]

/-- `statePathWeight` is additive under list concatenation. -/
theorem statePathWeight_append {H : SimpleGraph V} (P Q : List (OrientedState H)) :
    statePathWeight (P ++ Q) = statePathWeight P + statePathWeight Q := by
  simp [statePathWeight, List.map_append, List.sum_append]

/-- Centers along any chain in `stateDigraph H` are pairwise distinct. -/
theorem statePath_centers_inj {H : SimpleGraph V} (hH : H.Connected)
    {P : List (OrientedState H)} (hchain : P.IsChain (stateDigraph H).Adj)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (heq : (P[i]'hi).center = (P[j]'hj).center) : i = j := by
  by_contra hne
  have hdisj : Disjoint (P[i]'hi).ball (P[j]'hj).ball := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (P[j]'hj).disjoint_left_ball.mono_left (chain_ball_containment hH hchain hi hj hlt).1
    · exact ((P[i]'hi).disjoint_left_ball.mono_left
        (chain_ball_containment hH hchain hj hi hgt).1).symm
  have hm1 := (P[i]'hi).center_mem_ball
  rw [heq] at hm1
  exact Set.disjoint_left.mp hdisj hm1 (P[j]'hj).center_mem_ball

/-- Value of `statePathBroadcast P` at any center occurring along a chain `P` in `D(H)`. -/
theorem statePathBroadcast_apply_of_mem [DecidableEq V] {H : SimpleGraph V}
    (hH : H.Connected) {P : List (OrientedState H)} (hchain : P.IsChain (stateDigraph H).Adj)
    {σ : OrientedState H} (hσ : σ ∈ P) :
    statePathBroadcast P σ.center = σ.radius := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
  unfold statePathBroadcast
  have hfilt := filter_eq_singleton_of_unique
    (fun τ : OrientedState H => decide (τ.center = (P[i]'hi).center)) P i hi
    (by simp) (fun j hj hp => statePath_centers_inj hH hchain hj hi (of_decide_eq_true hp))
  simp [hfilt]

/-- Value of `statePathBroadcast P` at any vertex not appearing as a center of `P`. -/
theorem statePathBroadcast_apply_of_not_mem [DecidableEq V] {H : SimpleGraph V}
    {P : List (OrientedState H)} {v : V} (hno : ∀ σ ∈ P, σ.center ≠ v) :
    statePathBroadcast P v = 0 := by
  unfold statePathBroadcast
  have hfilt : (P.filter fun σ => σ.center = v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro σ hσ hEq
    exact hno σ hσ (of_decide_eq_true hEq)
  simp [hfilt]

/-- Every chain in `D(H)` has length at most `|V|` and weight at most `|V| * rad(H)`. -/
theorem statePath_length_and_weight_le [Fintype V] {H : SimpleGraph V} (hH : H.Connected)
    {P : List (OrientedState H)} (hchain : P.IsChain (stateDigraph H).Adj) :
    P.length ≤ Fintype.card V ∧ statePathWeight P ≤ Fintype.card V * graphRadius H := by
  have hlen : P.length ≤ Fintype.card V := by
    have hinj : Function.Injective (fun i : Fin P.length => (P[i.1]'i.2).center) :=
      fun i j h => Fin.ext (statePath_centers_inj hH hchain i.2 j.2 h)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hwt : statePathWeight P ≤ P.length * graphRadius H := by
    unfold statePathWeight
    have hle : ∀ r ∈ P.map OrientedState.radius, r ≤ graphRadius H := by
      intro r hr
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hr
      exact σ.radius_le_graphRadius
    simpa [List.length_map] using List.sum_le_length_nsmul (P.map OrientedState.radius) _ hle
  exact ⟨hlen, hwt.trans (Nat.mul_le_mul_right _ hlen)⟩

/-- **Lemma 4.4 (`lem:soundness`)**: For every directed path `P` in `D(H)` from a source state to
a sink state, `statePathBroadcast P` is an efficient dominating broadcast of `H` whose domination
graph is a path, and its cost equals `statePathWeight P`. -/
theorem statePathBroadcast_sound [Finite V] [DecidableEq V] {H : SimpleGraph V}
    (hH : H.Connected) {P : List (OrientedState H)} (hP : IsSourceToSinkPath H P) :
    IsPathEfficientBroadcast H (statePathBroadcast P) ∧
      broadcastCost (statePathBroadcast P) = statePathWeight P := by
  have := Fintype.ofFinite V
  have hlen_pos : 0 < P.length := List.length_pos_of_ne_nil hP.nonempty
  have harc_step : ∀ (k : ℕ) (hk : k + 1 < P.length),
      (stateDigraph H).Adj (P[k]'(Nat.lt_of_succ_lt hk)) (P[k + 1]'hk) :=
    fun k hk => List.isChain_iff_getElem.mp hP.chain k hk
  -- Step 1: Balls along `P` are pairwise disjoint.
  have hdisj_balls : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length), i ≠ j →
      Disjoint (P[i]'hi).ball (P[j]'hj).ball := by
    intro i j hi hj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub := (chain_ball_containment hH hP.chain hi hj hlt).1
      exact (P[j]'hj).disjoint_left_ball.mono_left hsub
    · have hsub := (chain_ball_containment hH hP.chain hj hi hgt).1
      exact ((P[i]'hi).disjoint_left_ball.mono_left hsub).symm
  -- Consequently, centers along `P` are pairwise distinct.
  have hcenters_inj : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length),
      (P[i]'hi).center = (P[j]'hj).center → i = j := by
    intro i j hi hj heq
    by_contra hne
    have hdisj := hdisj_balls hi hj hne
    have hm1 := (P[i]'hi).center_mem_ball
    have hm2 := (P[j]'hj).center_mem_ball
    rw [heq] at hm1
    exact Set.disjoint_left.mp hdisj hm1 hm2
  -- Evaluate `statePathBroadcast P` explicitly at every vertex.
  have hval_at : ∀ (i : ℕ) (hi : i < P.length),
      statePathBroadcast P (P[i]'hi).center = (P[i]'hi).radius := by
    intro i hi
    unfold statePathBroadcast
    have hfilt := filter_eq_singleton_of_unique
      (fun σ : OrientedState H => decide (σ.center = (P[i]'hi).center)) P i hi
      (by simp) (fun j hj hp => hcenters_inj hj hi (of_decide_eq_true hp))
    simp [hfilt]
  have hval_zero : ∀ v : V, (∀ (i : ℕ) (hi : i < P.length), (P[i]'hi).center ≠ v) →
      statePathBroadcast P v = 0 := by
    intro v hno
    unfold statePathBroadcast
    have hfilt : (P.filter fun σ => σ.center = v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro σ hσ hEq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact hno i hi (of_decide_eq_true hEq)
    simp [hfilt]
  have hpos_iff : ∀ v : V, 0 < statePathBroadcast P v ↔
      ∃ (i : ℕ) (hi : i < P.length), (P[i]'hi).center = v := by
    intro v
    constructor
    · intro hpos
      by_contra hno
      push Not at hno
      have h0 := hval_zero v hno
      omega
    · rintro ⟨i, hi, rfl⟩
      rw [hval_at i hi]
      exact (P[i]'hi).radius_pos
  -- Step 2: Union of balls along `P` covers all of `V`.
  let S : Set V := {x : V | ∃ (i : ℕ) (hi : i < P.length), x ∈ (P[i]'hi).ball}
  have hS_univ : ∀ x : V, x ∈ S := by
    intro z
    by_contra hz
    have h0S : (P[0]'hlen_pos).center ∈ S := ⟨0, hlen_pos, (P[0]'hlen_pos).center_mem_ball⟩
    obtain ⟨w⟩ := hH (P[0]'hlen_pos).center z
    -- Find an edge leaving `S`.
    have hcut : ∀ {a b : V} (q : H.Walk a b), a ∈ S → b ∉ S →
        ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
      intro a b q
      induction q with
      | nil => intro ha hnb; exact absurd ha hnb
      | @cons u v c hadj _ ih =>
        intro hu hnc
        by_cases hv : v ∈ S
        · exact ih hv hnc
        · exact ⟨u, hu, v, hv, hadj⟩
    obtain ⟨x, hxS, y, hyS, hxy⟩ := hcut w h0S hz
    obtain ⟨i, hi, hxi⟩ := hxS
    have hy_nb : y ∉ (P[i]'hi).ball := fun hyi => hyS ⟨i, hi, hyi⟩
    have hy_N : y ∈ openNeighborhood H (P[i]'hi).ball :=
      (mem_openNeighborhood_iff H).mpr ⟨hy_nb, x, hxi, hxy.symm⟩
    rcases (P[i]'hi).mem_left_or_right_of_not_mem_ball hy_nb with hyL | hyR
    · -- `y ∈ F^L_{σ_i}`, so `i > 0` and arc `σ_{i-1} → σ_i` puts `y ∈ X_{i-1} ⊆ S`.
      have hi0 : 0 < i := by
        by_contra h0
        have hi_eq : i = 0 := by omega
        have hhead : P[0]'hlen_pos = P.head hP.nonempty := by
          cases P with
          | nil => exact absurd rfl hP.nonempty
          | cons _ _ => rfl
        have hsrc : (P[i]'hi).leftSide = ∅ := by
          have := hP.head_isSource
          rw [OrientedState.isSource_iff, ← hhead] at this
          simpa [hi_eq] using this
        rw [hsrc] at hyL
        exact hyL
      have harc := harc_step (i - 1) (by omega)
      have hFL := (stateDigraph_adj_iff.mp harc).2.2.2.2
      have hsucc : i - 1 + 1 = i := by omega
      have hy_FL : y ∈ (P[i - 1 + 1]'(by omega)).leftFrontier := by
        rw [OrientedState.mem_leftFrontier_iff]
        simpa [hsucc] using And.intro hy_N hyL
      exact hyS ⟨i - 1, by omega, hFL hy_FL⟩
    · -- `y ∈ F^R_{σ_i}`, so `i + 1 < P.length` and arc `σ_i → σ_{i+1}` puts `y ∈ X_{i+1} ⊆ S`.
      have hiL : i + 1 < P.length := by
        by_contra hge
        have hi_eq : i = P.length - 1 := by omega
        have hlast : P[P.length - 1]'(by omega) = P.getLast hP.nonempty :=
          (List.getLast_eq_getElem hP.nonempty).symm
        have hsnk : (P[i]'hi).rightSide = ∅ := by
          have := hP.last_isSink
          rw [OrientedState.isSink_iff, ← hlast] at this
          simpa [hi_eq] using this
        rw [hsnk] at hyR
        exact hyR
      have harc := harc_step i hiL
      have hFR := (stateDigraph_adj_iff.mp harc).2.2.2.1
      exact hyS ⟨i + 1, hiL, hFR ⟨hy_N, hyR⟩⟩
  -- Step 3: `statePathBroadcast P` is dominating and efficient.
  have hdom : IsDominatingBroadcast H (statePathBroadcast P) := by
    refine ⟨fun v => ?_, fun x => ?_⟩
    · by_cases hpos : 0 < statePathBroadcast P v
      · obtain ⟨i, hi, rfl⟩ := (hpos_iff v).mp hpos
        rw [hval_at i hi]
        exact (P[i]'hi).radius_le_graphRadius.trans (graphRadius_le_diam hH)
      · omega
    · obtain ⟨i, hi, hxi⟩ := hS_univ x
      refine ⟨(P[i]'hi).center, ?_, ?_⟩
      · rw [hval_at i hi]; exact (P[i]'hi).radius_pos
      · rw [hval_at i hi]; exact hxi
  have heff : IsEfficientBroadcast H (statePathBroadcast P) := by
    refine ⟨hdom, fun u v hu hv huv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (hpos_iff u).mp hu
    obtain ⟨j, hj, rfl⟩ := (hpos_iff v).mp hv
    rw [hval_at i hi, hval_at j hj]
    exact hdisj_balls hi hj (fun hij => huv (by simp [hij]))
  -- Step 4: `dominationGraph H (statePathBroadcast P) ≃g pathGraph P.length`.
  have hpath : IsPathGraph (dominationGraph H (statePathBroadcast P)) := by
    rw [isPathGraph_iff]
    refine ⟨P.length, hlen_pos, ⟨?_⟩⟩
    let toActive : Fin P.length → {v : V // 0 < statePathBroadcast P v} :=
      fun i => ⟨(P[i.1]'i.2).center, (hpos_iff _).mpr ⟨i.1, i.2, rfl⟩⟩
    have hinj : Function.Injective toActive := fun i j hij => by
      have hc : (P[i.1]'i.2).center = (P[j.1]'j.2).center := congrArg Subtype.val hij
      exact Fin.ext (hcenters_inj i.2 j.2 hc)
    have hsurj : Function.Surjective toActive := fun ⟨v, hv⟩ => by
      obtain ⟨i, hi, hcv⟩ := (hpos_iff v).mp hv
      exact ⟨⟨i, hi⟩, Subtype.ext hcv⟩
    let e : Fin P.length ≃ {v : V // 0 < statePathBroadcast P v} :=
      Equiv.ofBijective toActive ⟨hinj, hsurj⟩
    have hadj_iff : ∀ i j : Fin P.length,
        (dominationGraph H (statePathBroadcast P)).Adj (e i) (e j) ↔
          (SimpleGraph.pathGraph P.length).Adj i j := by
      intro i j
      rw [dominationGraph_adj_iff, SimpleGraph.pathGraph_adj]
      have hci : (e i).1 = (P[i.1]'i.2).center := rfl
      have hcj : (e j).1 = (P[j.1]'j.2).center := rfl
      rw [hci, hcj, hval_at i.1 i.2, hval_at j.1 j.2]
      constructor
      · rintro ⟨hne, x, hx, y, hy, hxy⟩
        have hij_ne : i.1 ≠ j.1 := fun h => hne (congrArg e (Fin.ext h))
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · left
          by_contra hne_succ
          have hgap : i.1 + 1 < j.1 := by omega
          have hRj : (P[j.1]'j.2).ball ⊆ (P[i.1]'i.2).rightSide :=
            (chain_ball_containment hH hP.chain i.2 j.2 hlt).2
          have hy_R : y ∈ (P[i.1]'i.2).rightSide := hRj hy
          have hy_nb : y ∉ (P[i.1]'i.2).ball :=
            Set.disjoint_left.mp (P[i.1]'i.2).disjoint_right_ball hy_R
          have hy_FR : y ∈ (P[i.1]'i.2).rightFrontier :=
            ⟨(mem_openNeighborhood_iff H).mpr ⟨hy_nb, x, hx, hxy.symm⟩, hy_R⟩
          have harc := harc_step i.1 (by omega)
          have hy_next : y ∈ (P[i.1 + 1]'(by omega)).ball :=
            (stateDigraph_adj_iff.mp harc).2.2.2.1 hy_FR
          exact Set.disjoint_left.mp (hdisj_balls (by omega) j.2 (by omega)) hy_next hy
        · right
          by_contra hne_succ
          have hgap : j.1 + 1 < i.1 := by omega
          have hRi : (P[i.1]'i.2).ball ⊆ (P[j.1]'j.2).rightSide :=
            (chain_ball_containment hH hP.chain j.2 i.2 hgt).2
          have hx_R : x ∈ (P[j.1]'j.2).rightSide := hRi hx
          have hx_nb : x ∉ (P[j.1]'j.2).ball :=
            Set.disjoint_left.mp (P[j.1]'j.2).disjoint_right_ball hx_R
          have hx_FR : x ∈ (P[j.1]'j.2).rightFrontier :=
            ⟨(mem_openNeighborhood_iff H).mpr ⟨hx_nb, y, hy, hxy⟩, hx_R⟩
          have harc := harc_step j.1 (by omega)
          have hx_next : x ∈ (P[j.1 + 1]'(by omega)).ball :=
            (stateDigraph_adj_iff.mp harc).2.2.2.1 hx_FR
          exact Set.disjoint_left.mp (hdisj_balls (by omega) i.2 (by omega)) hx_next hx
      · rintro (hsucc | hsucc)
        · have harc := harc_step i.1 (by omega)
          have hdist := (stateDigraph_adj_iff.mp harc).2.1
          have hne : e i ≠ e j := fun h => by
            have := congrArg Fin.val (e.injective h)
            omega
          refine ⟨hne, ?_⟩
          have hji : P[i.1 + 1]'(by omega) = P[j.1]'j.2 := by simp [hsucc]
          rw [hji] at hdist
          exact (disjoint_and_adj_of_dist_eq hH hdist).2
        · have harc := harc_step j.1 (by omega)
          have hdist := (stateDigraph_adj_iff.mp harc).2.1
          have hne : e i ≠ e j := fun h => by
            have := congrArg Fin.val (e.injective h)
            omega
          refine ⟨hne, ?_⟩
          have hij : P[j.1 + 1]'(by omega) = P[i.1]'i.2 := by simp [hsucc]
          rw [hij] at hdist
          obtain ⟨y, hy, x, hx, hyx⟩ := (disjoint_and_adj_of_dist_eq hH hdist).2
          exact ⟨x, hx, y, hy, hyx.symm⟩
    exact ({ toEquiv := e, map_rel_iff' := fun {i j} => hadj_iff i j } :
      SimpleGraph.pathGraph P.length ≃g dominationGraph H (statePathBroadcast P)).symm
  -- Step 5: Cost equals `statePathWeight P`.
  have hcost : broadcastCost (statePathBroadcast P) = statePathWeight P := by
    rw [broadcastCost_eq_sum]
    let Cfin : Finset V := Finset.univ.image fun i : Fin P.length => (P[i.1]'i.2).center
    have hsplit : ∑ v : V, statePathBroadcast P v =
        (∑ v ∈ Cfin, statePathBroadcast P v) + ∑ v ∈ Cfinᶜ, statePathBroadcast P v :=
      (Finset.sum_add_sum_compl Cfin _).symm
    have hcompl0 : ∑ v ∈ Cfinᶜ, statePathBroadcast P v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      apply hval_zero
      intro i hi hcv
      apply Finset.mem_compl.mp hv
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hcv⟩
    have hCfin : ∑ v ∈ Cfin, statePathBroadcast P v =
        ∑ i : Fin P.length, (P[i.1]'i.2).radius := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => hval_at i.1 i.2
      · intro i _ j _ hij
        exact Fin.ext (hcenters_inj i.2 j.2 hij)
    have hsum_list : ∑ i : Fin P.length, (P[i.1]'i.2).radius = statePathWeight P :=
      sum_fin_getElem_eq_map_sum OrientedState.radius P
    rw [hsplit, hcompl0, Nat.add_zero, hCfin, hsum_list]
  exact ⟨⟨heff, hpath⟩, hcost⟩

/-- **Lemma 4.5 (`lem:completeness`)**: Let `f` be a minimum-cost efficient dominating broadcast
of `H` among those whose domination graph is a path (`IsOptimalPathBroadcast H f`). Then there is
a source-to-sink directed path `P` in `D(H)` whose state weights sum to `broadcastCost f`. -/
theorem exists_statePath_of_optimalPathBroadcast [Finite V] [Nontrivial V] {H : SimpleGraph V}
    (hH : H.Connected) {f : V → ℕ} (hf : IsOptimalPathBroadcast H f) :
    ∃ P : List (OrientedState H), IsSourceToSinkPath H P ∧ statePathWeight P = broadcastCost f := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨t, ht1, ⟨e⟩⟩ := isPathGraph_iff.mp hf.isPathEfficient.isPath
  let heff := hf.isPathEfficient.isEfficient
  let a : Fin t → {v : V // 0 < f v} := fun i => e.symm i
  let X : Fin t → Set V := fun i => closedBall H (a i).1 (f (a i).1)
  have ha_inj : Function.Injective a := e.symm.injective
  have ha_surj : Function.Surjective a := e.symm.surjective
  have hX_disj : ∀ i j : Fin t, i ≠ j → Disjoint (X i) (X j) := fun i j hij =>
    heff.pairwise_disjoint (a i).1 (a j).1 (a i).2 (a j).2
      (fun h => hij (ha_inj (Subtype.ext h)))
  have hX_adj_iff : ∀ i j : Fin t,
      (∃ x ∈ X i, ∃ y ∈ X j, H.Adj x y) → i ≠ j → i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j hadj hne
    have hdom_adj : (dominationGraph H f).Adj (a i) (a j) :=
      dominationGraph_adj_iff.mpr ⟨fun h => hne (ha_inj h), hadj⟩
    have hpath_adj : (SimpleGraph.pathGraph t).Adj i j := by
      simpa [a] using e.map_rel_iff.mpr hdom_adj
    exact (SimpleGraph.pathGraph_adj).mp hpath_adj
  have hX_adj_succ : ∀ (k : ℕ) (hk : k + 1 < t),
      ∃ x ∈ X ⟨k, by omega⟩, ∃ y ∈ X ⟨k + 1, hk⟩, H.Adj x y := by
    intro k hk
    have hp : (SimpleGraph.pathGraph t).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    have hd : (dominationGraph H f).Adj (a ⟨k, by omega⟩) (a ⟨k + 1, hk⟩) :=
      e.symm.map_rel_iff.mpr hp
    exact (dominationGraph_adj_iff.mp hd).2
  -- Helper: any contiguous union `⋃_{l ≤ k < r} X k` with `l < r` induces a connected subgraph.
  have hrange_conn : ∀ (l r : ℕ) (hlr : l < r) (hrt : r ≤ t),
      (H.induce {x : V | ∃ j : Fin t, l ≤ j.1 ∧ j.1 < r ∧ x ∈ X j}).Connected := by
    intro l r hlr hrt
    obtain ⟨d, rfl⟩ : ∃ d, r = l + 1 + d := ⟨r - (l + 1), by omega⟩
    induction d with
    | zero =>
      have hset : {x : V | ∃ j : Fin t, l ≤ j.1 ∧ j.1 < l + 1 + 0 ∧ x ∈ X j} =
          X ⟨l, by omega⟩ := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj1, hj2, hxj⟩
          have hjeq : j = ⟨l, by omega⟩ := Fin.ext (by simp; omega)
          rwa [← hjeq]
        · intro hx
          exact ⟨⟨l, by omega⟩, by simp, by simp, hx⟩
      rw [hset]
      exact connected_induce_closedBall H (a ⟨l, by omega⟩).1 (f (a ⟨l, by omega⟩).1)
    | succ d' ih =>
      have hA_conn := ih (by omega) (by omega)
      have hB_conn := connected_induce_closedBall H
        (a ⟨l + 1 + d', by omega⟩).1 (f (a ⟨l + 1 + d', by omega⟩).1)
      have hset : {x : V | ∃ j : Fin t, l ≤ j.1 ∧ j.1 < l + 1 + (d' + 1) ∧ x ∈ X j} =
          {x : V | ∃ j : Fin t, l ≤ j.1 ∧ j.1 < l + 1 + d' ∧ x ∈ X j} ∪
            X ⟨l + 1 + d', by omega⟩ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨j, hj1, hj2, hxj⟩
          by_cases hlt : j.1 < l + 1 + d'
          · exact Or.inl ⟨j, hj1, hlt, hxj⟩
          · right
            have hjeq : j = ⟨l + 1 + d', by omega⟩ := Fin.ext (by simp; omega)
            rwa [← hjeq]
        · rintro (⟨j, hj1, hj2, hxj⟩ | hx)
          · exact ⟨j, hj1, by omega, hxj⟩
          · exact ⟨⟨l + 1 + d', by omega⟩, by dsimp only; omega, by simp, hx⟩
      rw [hset]
      obtain ⟨x₁, hx₁, x₂, hx₂, hxy⟩ := hX_adj_succ (l + d') (by omega)
      exact OrientedState.connected_induce_union_of_adj hA_conn hB_conn
        ⟨⟨l + d', by omega⟩, by simp, by simp, hx₁⟩
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx₂) hxy
  -- Construct state `σ i` for each `i : Fin t`.
  let Lset : Fin t → Set V := fun i => {x : V | ∃ j : Fin t, j.1 < i.1 ∧ x ∈ X j}
  let Rset : Fin t → Set V := fun i => {x : V | ∃ j : Fin t, i.1 < j.1 ∧ x ∈ X j}
  let mkState : Fin t → OrientedState H := fun i =>
    { center := (a i).1
      radius := f (a i).1
      leftSide := Lset i
      rightSide := Rset i
      radius_pos := (a i).2
      radius_le_graphRadius := le_graphRadius_of_isOptimalPathBroadcast hH
        hf (a i).1
      disjoint_left_ball := by
        rw [Set.disjoint_left]
        rintro x ⟨j, hji, hxj⟩ hxi
        exact Set.disjoint_left.mp (hX_disj j i (fun h => by subst h; omega)) hxj hxi
      disjoint_right_ball := by
        rw [Set.disjoint_left]
        rintro x ⟨j, hij, hxj⟩ hxi
        exact Set.disjoint_left.mp (hX_disj j i (fun h => by subst h; omega)) hxj hxi
      disjoint_left_right := by
        rw [Set.disjoint_left]
        rintro x ⟨j, hji, hxj⟩ ⟨k, hik, hxk⟩
        exact Set.disjoint_left.mp (hX_disj j k (fun h => by subst h; omega)) hxj hxk
      union_eq_compl := by
        ext x
        simp only [Set.mem_union, Set.mem_compl_iff, Lset, Rset, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨j, hji, hxj⟩ | ⟨j, hij, hxj⟩) hxi
          · exact Set.disjoint_left.mp (hX_disj j i (fun h => by subst h; omega)) hxj hxi
          · exact Set.disjoint_left.mp (hX_disj j i (fun h => by subst h; omega)) hxj hxi
        · intro hnot
          obtain ⟨v, hv, hxv⟩ := heff.isDominating.dominates x
          obtain ⟨j, hj⟩ := ha_surj ⟨v, hv⟩
          have hxj : x ∈ X j := by
            have hveq : (a j).1 = v := congrArg Subtype.val hj
            simpa [X, hveq] using hxv
          have hij_ne : j.1 ≠ i.1 := by
            intro h
            have hjeq : j = i := Fin.ext h
            exact hnot (hjeq ▸ hxj)
          rcases lt_or_gt_of_ne hij_ne with hlt | hgt
          · exact Or.inl ⟨j, hlt, hxj⟩
          · exact Or.inr ⟨j, hgt, hxj⟩
      connected_left := fun hne => by
        obtain ⟨_, j, hji, _⟩ := hne
        have hset : Lset i = {x : V | ∃ k : Fin t, 0 ≤ k.1 ∧ k.1 < i.1 ∧ x ∈ X k} := by
          ext x; simp [Lset]
        rw [hset]
        exact hrange_conn 0 i.1 (by omega) (Nat.le_of_lt i.2)
      connected_right := fun hne => by
        obtain ⟨_, j, hij, _⟩ := hne
        have hset : Rset i = {x : V | ∃ k : Fin t, i.1 + 1 ≤ k.1 ∧ k.1 < t ∧ x ∈ X k} := by
          ext x
          simp only [Rset, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨k, hik, hxk⟩; exact ⟨k, by omega, k.2, hxk⟩
          · rintro ⟨k, hik, _, hxk⟩; exact ⟨k, by omega, hxk⟩
        rw [hset]
        exact hrange_conn (i.1 + 1) t (by omega) le_rfl
      no_adj_left_right := by
        rintro x ⟨j, hji, hxj⟩ y ⟨k, hik, hyk⟩ hxy
        have h1 := hX_adj_iff j k ⟨x, hxj, y, hyk, hxy⟩ (fun h => by subst h; omega)
        omega }
  let P : List (OrientedState H) := List.ofFn mkState
  have hP_len : P.length = t := List.length_ofFn
  have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP_get : ∀ (k : ℕ) (hk : k < P.length), P[k]'hk = mkState ⟨k, by omega⟩ := fun k hk => by
    simp [P]
  -- Verify `P` is a source-to-sink path in `D(H)`.
  have hchain : P.IsChain (stateDigraph H).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hP_get k (Nat.lt_of_succ_lt hk), hP_get (k + 1) hk, stateDigraph_adj_iff]
    let i : Fin t := ⟨k, by omega⟩
    let j : Fin t := ⟨k + 1, by omega⟩
    have hij_ne : i ≠ j := fun h => by
      have hv := congrArg Fin.val h
      simp only [i, j] at hv
      omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hxy⟩ := hX_adj_succ k (by omega)
    refine ⟨⟨⟨(a j).1, j, by simp [j], mem_closedBall_self H _ _⟩,
      ⟨(a i).1, i, by simp [i], mem_closedBall_self H _ _⟩⟩,
      ?_, ⟨⟨j, by simp [j], mem_closedBall_self H _ _⟩,
        ⟨i, by simp [i], mem_closedBall_self H _ _⟩⟩, ?_, ?_⟩
    · exact (disjoint_ball_adj_iff_dist_eq hH (hX_disj i j hij_ne)).mp ⟨x₁, hx₁, x₂, hx₂, hxy⟩
    · rintro y ⟨hyN, ⟨m, him, hym⟩⟩
      obtain ⟨_, x, hx, hyx⟩ := (mem_openNeighborhood_iff H).mp hyN
      have hadj := hX_adj_iff i m ⟨x, hx, y, hym, hyx.symm⟩ (fun h => by subst h; omega)
      have hmj : m = j := Fin.ext (by simp only [i, j] at him hadj ⊢; omega)
      exact show y ∈ X j from hmj ▸ hym
    · rintro y ⟨hyN, ⟨m, hmj, hym⟩⟩
      obtain ⟨_, x, hx, hyx⟩ := (mem_openNeighborhood_iff H).mp hyN
      have hadj := hX_adj_iff j m ⟨x, hx, y, hym, hyx.symm⟩ (fun h => by subst h; omega)
      have hmi : m = i := Fin.ext (by simp only [i, j] at hmj hadj ⊢; omega)
      exact show y ∈ X i from hmi ▸ hym
  have hsrc : (P.head hP_ne).IsSource := by
    rw [OrientedState.isSource_iff]
    have h0 : P.head hP_ne = P[0]'(by omega) := List.head_eq_getElem hP_ne
    rw [h0, hP_get 0 (by omega)]
    ext x
    simp only [mkState, Lset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro j hj
    exact absurd hj (Nat.not_lt_zero _)
  have hsnk : (P.getLast hP_ne).IsSink := by
    rw [OrientedState.isSink_iff]
    have hlast : P.getLast hP_ne = P[P.length - 1]'(by omega) := List.getLast_eq_getElem hP_ne
    rw [hlast, hP_get (P.length - 1) (by omega)]
    ext x
    simp only [mkState, Rset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro j hj
    omega
  -- Verify `statePathWeight P = broadcastCost f`.
  have hweight : statePathWeight P = broadcastCost f := by
    rw [broadcastCost_eq_sum]
    unfold statePathWeight
    have hsum_P : (P.map OrientedState.radius).sum = ∑ i : Fin t, f (a i).1 := by
      rw [← sum_fin_getElem_eq_map_sum OrientedState.radius P]
      refine Finset.sum_equiv (finCongr hP_len) (fun _ => by simp) fun i _ => ?_
      rw [hP_get i.1 i.2]
      rfl
    rw [hsum_P]
    let Afin : Finset V := Finset.univ.image fun i : Fin t => (a i).1
    have hsplit : ∑ v : V, f v = (∑ v ∈ Afin, f v) + ∑ v ∈ Afinᶜ, f v :=
      (Finset.sum_add_sum_compl Afin f).symm
    have hcompl0 : ∑ v ∈ Afinᶜ, f v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      by_contra hne
      have hpos : 0 < f v := Nat.pos_of_ne_zero hne
      obtain ⟨i, hi⟩ := ha_surj ⟨v, hpos⟩
      apply Finset.mem_compl.mp hv
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩
    have hAfin : ∑ v ∈ Afin, f v = ∑ i : Fin t, f (a i).1 := by
      rw [Finset.sum_image]
      intro i _ j _ hij
      exact ha_inj (Subtype.ext hij)
    rw [hsplit, hcompl0, Nat.add_zero, hAfin]
  exact ⟨P, ⟨hP_ne, hchain, hsrc, hsnk⟩, hweight⟩

/-- Exact characterization of `γ_path(H)` as the minimum weight of a source-to-sink path in
`D(H)`. -/
theorem pathBroadcastDominationNumber_eq_sInf_statePathWeight [Finite V] [Nontrivial V]
    {H : SimpleGraph V} (hH : H.Connected) :
    pathBroadcastDominationNumber H =
      sInf {c : ℕ | ∃ P : List (OrientedState H),
        IsSourceToSinkPath H P ∧ statePathWeight P = c} := by
  classical
  obtain ⟨f, hf⟩ := exists_optimalPathBroadcast hH
  obtain ⟨P₀, hP₀, hP₀w⟩ := exists_statePath_of_optimalPathBroadcast hH hf
  have hle1 : sInf {c : ℕ | ∃ P : List (OrientedState H),
      IsSourceToSinkPath H P ∧ statePathWeight P = c} ≤ pathBroadcastDominationNumber H := by
    rw [← hf.cost_eq, ← hP₀w]
    exact Nat.sInf_le ⟨P₀, hP₀, rfl⟩
  have hle2 : pathBroadcastDominationNumber H ≤
      sInf {c : ℕ | ∃ P : List (OrientedState H),
        IsSourceToSinkPath H P ∧ statePathWeight P = c} := by
    refine le_csInf ⟨statePathWeight P₀, P₀, hP₀, rfl⟩ ?_
    rintro c ⟨P, hP, rfl⟩
    obtain ⟨hpath, hcost⟩ := statePathBroadcast_sound hH hP
    rw [← hcost]
    exact pathBroadcastDominationNumber_le_cost hpath
  exact le_antisymm hle2 hle1

end StateDigraphCore

section RequirementValue

variable {V : Type*}

/-- **Requirement value `Req(v, p, C, w)`** (Section 4.5):
`max {dist_H(w, z) : z ∈ N_H(B_H(v, p)) ∩ C}`, with value `0` when `N_H(B_H(v, p)) ∩ C = ∅`. -/
noncomputable def reqValue [Fintype V] (H : SimpleGraph V) (v : V) (p : ℕ) (C : Set V)
    (w : V) : ℕ :=
  let _ := Classical.decPred (fun z : V => z ∈ openNeighborhood H (closedBall H v p) ∧ z ∈ C)
  (Finset.univ.filter fun z : V => z ∈ openNeighborhood H (closedBall H v p) ∧ z ∈ C).sup
    (fun z => H.dist w z)

/-- Section 4.5 equivalence: on a connected graph `H`,
`N_H(B_H(v, p)) ∩ C ⊆ B_H(w, q) ↔ Req(v, p, C, w) ≤ q`. -/
theorem frontier_subset_closedBall_iff_reqValue_le [Fintype V] {H : SimpleGraph V}
    (hH : H.Connected) (v : V) (p : ℕ) (C : Set V) (w : V) (q : ℕ) :
    openNeighborhood H (closedBall H v p) ∩ C ⊆ closedBall H w q ↔
      reqValue H v p C w ≤ q := by
  classical
  unfold reqValue
  rw [Finset.sup_le_iff]
  constructor
  · intro hsub z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact (mem_closedBall_iff_dist hH).mp (hsub hz)
  · intro hle z hz
    rw [mem_closedBall_iff_dist hH]
    exact hle z (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hz)

end RequirementValue

end Papers.arxiv_2605_20526
