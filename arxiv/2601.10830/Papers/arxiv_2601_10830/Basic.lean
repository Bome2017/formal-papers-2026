module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayman Badawi, "On the $m$-graph of a finite
   Abelian Group", arXiv:2601.10830, https://arxiv.org/abs/2601.10830. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Nat.Squarefree
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Data.ZMod.Torsion

/-!
# The $m$-Graph of a Finite Abelian Group (General Theory)

Foundational definitions and general connectedness results for the $m$-graph of a group
(Ayman Badawi, *On the $m$-graph of a finite Abelian Group*, `arXiv:2601.10830`), following
Sections 1 and 2 of the paper.

## Main declarations

* `SimpleGraph.orbitGraph`, `SimpleGraph.orbitHit`: the undirected functional orbit graph of a
  self-map `f : α → α`, together with hitting-time, tree, and root-distance characterizations
  when every vertex reaches a fixed point `z` under iteration of `f`.
* `Group.mGraph`, `AddGroup.mGraph`, `AddCommGroup.prodMGraph`: the multiplicative and additive
  $m$-graphs `m-G(G)` and the product $m$-graph
  `(d_1, \dots, d_r)-PG(\prod_j \mathbb{Z}/n_j\mathbb{Z})`, together with functorial graph
  isomorphisms (`Equiv.orbitGraphIso`, `MulEquiv.mGraphIso`, `AddEquiv.mGraphIso`,
  `Group.mGraphIsoAdditive`, `AddGroup.mGraphIsoMultiplicative`,
  `AddCommGroup.prodMGraphFinTwoIso`).
* `SimpleGraph.IsTree.chromaticNumber_eq_two`, `SimpleGraph.IsTree.isPath_length_eq_dist`,
  `SimpleGraph.IsTree.isPath_length_le_diam`, `SimpleGraph.IsTree.exists_isPath_length_eq_diam`,
  `SimpleGraph.IsTree.diam_eq_sSup_path_length`: chromatic number `2` for nontrivial trees and the
  longest-path characterization of tree diameter.
* `AddGroup.connected_mGraph_zmod_four_two`, `AddGroup.isTree_mGraph_zmod_four_two`,
  `AddGroup.not_connected_mGraph_zmod_six_two`, `AddGroup.connected_mGraph_zmod_six_24`: concrete
  connectedness and disconnectedness witnesses for $\mathbb{Z}/4\mathbb{Z}$ and
  $\mathbb{Z}/6\mathbb{Z}$.
* `AddGroup.connected_mGraph_iff`, `AddGroup.connected_mGraph_iff_forall_prime_dvd`,
  `Group.connected_mGraph_iff`: connectedness of the $m$-graph of a finite abelian group holds if
  and only if every prime dividing `Nat.card H` divides `m` (equivalently `Nat.gcd m (Nat.card H)`).
* `AddGroup.connected_mGraph_iff_exists_mul_of_squarefree`,
  `Group.connected_mGraph_iff_exists_mul_of_squarefree`: when `Nat.card H` is squarefree and
  `1 < m`, connectedness is equivalent to `m` being a positive multiple of `Nat.card H`.
* `ZMod.exists_mul_eq_iff`, `ZMod.natCard_mul_eq`,
  `AddGroup.nsmul_ne_self_of_forall_prime_dvd`, `ZMod.nsmul_ne_self_of_forall_prime_dvd`: linear
  congruence solvability, exact solution counts in `ZMod n`, and absence of nonzero fixed points
  under multiplication by `m`.

## Source correspondence

* `Badawi_m_graph_finite_abelian_group.tex`:
  * Section 1 definitions & Remark: `Group.mGraph`, `AddGroup.mGraph`,
    `SimpleGraph.IsTree.chromaticNumber_eq_two`, `SimpleGraph.IsTree.isPath_length_eq_dist`,
    `SimpleGraph.IsTree.isPath_length_le_diam`, `SimpleGraph.IsTree.exists_isPath_length_eq_diam`,
    `SimpleGraph.IsTree.diam_eq_sSup_path_length`.
  * `\label{E1}` & Section 2 Remark: `AddGroup.connected_mGraph_zmod_four_two`,
    `AddGroup.isTree_mGraph_zmod_four_two`, `AddGroup.not_connected_mGraph_zmod_six_two`.
  * `\label{T1}`: `AddGroup.connected_mGraph_iff`, `AddGroup.connected_mGraph_iff_forall_prime_dvd`,
    `Group.connected_mGraph_iff`.
  * `\label{C1}`: `AddGroup.connected_mGraph_iff_exists_mul_of_squarefree`,
    `Group.connected_mGraph_iff_exists_mul_of_squarefree`.
  * `\label{E2}`: `AddGroup.connected_mGraph_zmod_six_24`.
  * `\label{L1}`: `ZMod.exists_mul_eq_iff`, `ZMod.natCard_mul_eq`,
    `AddGroup.nsmul_ne_self_of_forall_prime_dvd`, `ZMod.nsmul_ne_self_of_forall_prime_dvd`.
  * Section 4 (`(d_1, \dots, d_r)-PG`): `AddCommGroup.prodMGraph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10830

/-! ### Orbit graphs and hitting times -/

namespace SimpleGraph

open _root_.SimpleGraph

section OrbitGraph

/-- The undirected orbit graph of a self-map `f : α → α`: distinct vertices `u` and `v` are
adjacent if and only if `f u = v` or `f v = u`. -/
def orbitGraph {α : Type*} (f : α → α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ (f u = v ∨ f v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.orbitGraph`. -/
lemma orbitGraph_def {α : Type*} (f : α → α) :
    orbitGraph f =
      { Adj := fun u v ↦ u ≠ v ∧ (f u = v ∨ f v = u)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem orbitGraph_adj {α : Type*} (f : α → α) {u v : α} :
    (orbitGraph f).Adj u v ↔ u ≠ v ∧ (f u = v ∨ f v = u) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.orbitGraph` when equality on `α` is decidable. -/
instance instDecidableRelOrbitGraphAdj {α : Type*} [DecidableEq α] (f : α → α) :
    DecidableRel (orbitGraph f).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (f u = v ∨ f v = u)) (orbitGraph_adj f).symm

/-- A bijection intertwining two self-maps induces an isomorphism between their orbit graphs. -/
def Equiv.orbitGraphIso {α β : Type*} {f : α → α} {g : β → β} (e : α ≃ β)
    (he : ∀ x, e (f x) = g (e x)) : orbitGraph f ≃g orbitGraph g where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp only [orbitGraph_adj, Equiv.apply_eq_iff_eq, ne_eq]
    rw [← he u, ← he v, e.apply_eq_iff_eq, e.apply_eq_iff_eq]

@[simp]
theorem Equiv.orbitGraphIso_apply {α β : Type*} {f : α → α} {g : β → β} (e : α ≃ β)
    (he : ∀ x, e (f x) = g (e x)) (x : α) :
    Equiv.orbitGraphIso e he x = e x := rfl

@[simp]
theorem Equiv.orbitGraphIso_symm_apply {α β : Type*} {f : α → α} {g : β → β} (e : α ≃ β)
    (he : ∀ x, e (f x) = g (e x)) (y : β) :
    (Equiv.orbitGraphIso e he).symm y = e.symm y := rfl

end OrbitGraph

section OrbitHit

variable {α : Type*} (f : α → α) (z : α) (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z)

/-- The least number of iterates of `f` needed to send `x` to `z`. -/
noncomputable def orbitHit (x : α) : ℕ :=
  @Nat.find (fun r ↦ (f^[r]) x = z) (Classical.decPred _) (hreach x)

/-- Definitional expansion of `SimpleGraph.orbitHit`. -/
lemma orbitHit_def (x : α) :
    orbitHit f z hreach x = @Nat.find (fun r ↦ (f^[r]) x = z) (Classical.decPred _) (hreach x) :=
  rfl

/-- Iterating `f` `orbitHit f z hreach x` times from `x` reaches `z`. -/
theorem orbitHit_iterate_eq (x : α) : (f^[orbitHit f z hreach x]) x = z := by
  classical
  exact Nat.find_spec (hreach x)

/-- `orbitHit f z hreach x` is minimal among iterate counts reaching `z`. -/
theorem orbitHit_min {x : α} {r : ℕ} (hr : (f^[r]) x = z) : orbitHit f z hreach x ≤ r := by
  classical
  exact Nat.find_min' (hreach x) hr

@[simp]
theorem orbitHit_eq_zero_iff {x : α} : orbitHit f z hreach x = 0 ↔ x = z := by
  constructor
  · intro hx
    have hspec := orbitHit_iterate_eq f z hreach x
    rwa [hx, Function.iterate_zero, id_eq] at hspec
  · intro hx
    rw [hx]
    exact Nat.eq_zero_of_le_zero (orbitHit_min f z hreach (x := z) rfl)

/-- Any vertex distinct from `z` has strictly positive hitting time under `f`. -/
theorem orbitHit_pos_of_ne {x : α} (hx : x ≠ z) : 0 < orbitHit f z hreach x :=
  Nat.pos_of_ne_zero (fun h ↦ hx ((orbitHit_eq_zero_iff f z hreach).mp h))

/-- Stepping once by `f` from `x ≠ z` decreases the hitting time to `z` by `1`. -/
theorem orbitHit_apply_eq_sub_one {x : α} (hx : x ≠ z) :
    orbitHit f z hreach (f x) = orbitHit f z hreach x - 1 := by
  have hpos := orbitHit_pos_of_ne f z hreach hx
  apply le_antisymm
  · refine orbitHit_min f z hreach ?_
    rw [← Function.iterate_succ_apply f (orbitHit f z hreach x - 1) x,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact orbitHit_iterate_eq f z hreach x
  · refine Nat.sub_le_of_le_add (orbitHit_min f z hreach ?_)
    rw [Function.iterate_add_apply, Function.iterate_one]
    exact orbitHit_iterate_eq f z hreach (f x)

private lemma orbitGraph_exists_walk_le_of_iterate {x : α} :
    ∀ {r : ℕ}, (f^[r]) x = z → ∃ p : (orbitGraph f).Walk x z, p.length ≤ r := by
  intro r
  induction r generalizing x with
  | zero =>
    intro hr
    rw [Function.iterate_zero, id_eq] at hr
    subst hr
    exact ⟨Walk.nil, le_rfl⟩
  | succ r ih =>
    intro hr
    rw [Function.iterate_succ_apply] at hr
    obtain ⟨p, hp⟩ := ih hr
    by_cases hfx : x = f x
    · refine ⟨p.copy hfx.symm rfl, ?_⟩
      rw [Walk.length_copy]
      exact hp.trans (Nat.le_succ r)
    · refine ⟨Walk.cons ((orbitGraph_adj f).mpr ⟨hfx, Or.inl rfl⟩) p, ?_⟩
      simpa [Walk.length_cons] using Nat.succ_le_succ hp

end OrbitHit

section OrbitTree

variable {α : Type*} (f : α → α) (z : α)

/-- If every orbit under `f` eventually hits `z`, then `SimpleGraph.orbitGraph f` is connected. -/
theorem orbitGraph_connected_of_forall_iterate
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) : (orbitGraph f).Connected := by
  have : Nonempty α := ⟨z⟩
  refine Connected.mk (fun u v ↦ ?_)
  obtain ⟨ru, hru⟩ := hreach u
  obtain ⟨rv, hrv⟩ := hreach v
  obtain ⟨pu, -⟩ := orbitGraph_exists_walk_le_of_iterate f z hru
  obtain ⟨pv, -⟩ := orbitGraph_exists_walk_le_of_iterate f z hrv
  exact (pu.append pv.reverse).reachable

private lemma eq_apply_of_orbitGraph_adj_of_orbitHit_le
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) {v u : α}
    (hvu : (orbitGraph f).Adj v u) (hle : orbitHit f z hreach u ≤ orbitHit f z hreach v) :
    u = f v := by
  rcases hvu with ⟨hne, rfl | hfu⟩
  · rfl
  · exfalso
    by_cases huz : u = z
    · subst huz
      exact hne (hfz.symm.trans hfu).symm
    · have hhit := orbitHit_apply_eq_sub_one f z hreach huz
      have hpos := orbitHit_pos_of_ne f z hreach huz
      rw [hfu] at hhit
      omega

/-- Adjacent vertices in `SimpleGraph.orbitGraph f` differ in hitting time by at most `1`. -/
theorem orbitHit_le_add_one_of_adj
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) {u v : α}
    (huv : (orbitGraph f).Adj u v) :
    orbitHit f z hreach u ≤ orbitHit f z hreach v + 1 := by
  rcases huv with ⟨hne, rfl | hfv⟩
  · by_cases huz : u = z
    · rw [huz, (orbitHit_eq_zero_iff f z hreach).mpr rfl]
      exact Nat.zero_le _
    · have hhit := orbitHit_apply_eq_sub_one f z hreach huz
      omega
  · by_cases hvz : v = z
    · exfalso
      subst hvz
      rw [hfz] at hfv
      exact hne hfv.symm
    · have hhit := orbitHit_apply_eq_sub_one f z hreach hvz
      rw [hfv] at hhit
      omega

/-- Along any walk in `SimpleGraph.orbitGraph f`, the hitting time at the start is bounded by the
hitting time at the end plus the walk length. -/
theorem orbitHit_le_add_walk_length
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) :
    ∀ {u v : α} (p : (orbitGraph f).Walk u v),
      orbitHit f z hreach u ≤ orbitHit f z hreach v + p.length
  | _, _, Walk.nil => by simp
  | _, _, Walk.cons hadj p => by
    have h1 := orbitHit_le_add_one_of_adj f z hreach hfz hadj
    have h2 := orbitHit_le_add_walk_length hreach hfz p
    rw [Walk.length_cons]
    omega

/-- If `f z = z` and every orbit under `f` eventually hits `z`, then `SimpleGraph.orbitGraph f` is
acyclic. -/
theorem orbitGraph_isAcyclic_of_forall_iterate
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) :
    (orbitGraph f).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (orbitHit f z hreach) ?_
  intro v u w hvu hvw hu hw
  rw [eq_apply_of_orbitGraph_adj_of_orbitHit_le f z hreach hfz hvu hu,
    eq_apply_of_orbitGraph_adj_of_orbitHit_le f z hreach hfz hvw hw]

/-- If `f z = z` and every orbit under `f` eventually hits `z`, then `SimpleGraph.orbitGraph f` is a
tree. -/
theorem orbitGraph_isTree_of_forall_iterate
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) :
    (orbitGraph f).IsTree where
  connected := orbitGraph_connected_of_forall_iterate f z hreach
  isAcyclic := orbitGraph_isAcyclic_of_forall_iterate f z hreach hfz

/-- In the orbit tree rooted at `z`, the graph distance from `x` to `z` equals the hitting time
`orbitHit f z hreach x`. -/
theorem orbitGraph_dist_eq_orbitHit
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) (x : α) :
    (orbitGraph f).dist x z = orbitHit f z hreach x := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := orbitGraph_exists_walk_le_of_iterate f z (orbitHit_iterate_eq f z hreach x)
    exact (dist_le p).trans hp
  · obtain ⟨p, hp⟩ :=
      (orbitGraph_connected_of_forall_iterate f z hreach).exists_walk_length_eq_dist x z
    have hle := orbitHit_le_add_walk_length f z hreach hfz p
    have hz : orbitHit f z hreach z = 0 := (orbitHit_eq_zero_iff f z hreach).mpr rfl
    omega

/-- In the orbit tree rooted at `z`, there is a path from `x` to `z` of length equal to
`orbitHit f z hreach x`. -/
theorem orbitGraph_exists_path_length_eq_orbitHit
    (hreach : ∀ x : α, ∃ r : ℕ, (f^[r]) x = z) (hfz : f z = z) (x : α) :
    ∃ p : (orbitGraph f).Walk x z, p.IsPath ∧ p.length = orbitHit f z hreach x := by
  obtain ⟨p, hp, hlen⟩ :=
    (orbitGraph_connected_of_forall_iterate f z hreach).exists_path_of_dist x z
  exact ⟨p, hp, hlen.trans (orbitGraph_dist_eq_orbitHit f z hreach hfz x)⟩

end OrbitTree

/-! ### Chromatic number and diameter of trees (Section 1 Remark) -/

namespace IsTree

/-- Every tree on a nontrivial vertex type has chromatic number `2`. -/
theorem chromaticNumber_eq_two {V : Type*} {G : SimpleGraph V} [Nontrivial V] (hT : G.IsTree) :
    G.chromaticNumber = 2 := by
  apply le_antisymm hT.chromaticNumber_le_two
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p, _⟩ := hT.connected.exists_isPath u v
  exact two_le_chromaticNumber_of_adj (p.adj_snd (Walk.not_nil_of_ne huv))

/-- In a tree, every path between `u` and `v` has length equal to `G.dist u v`. -/
theorem isPath_length_eq_dist {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq_path, hq_dist⟩ := hT.connected.exists_path_of_dist u v
  rw [(hT.existsUnique_path u v).unique hp hq_path, hq_dist]

/-- In a finite tree, the length of any path is at most `G.diam`. -/
theorem isPath_length_le_diam {V : Type*} {G : SimpleGraph V} [Finite V] (hT : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length ≤ G.diam := by
  have : Nonempty V := hT.connected.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hT.connected
  rw [isPath_length_eq_dist hT hp]
  exact dist_le_diam hediam

/-- Every nonempty tree contains a path whose length equals `G.diam`. -/
theorem exists_isPath_length_eq_diam {V : Type*} {G : SimpleGraph V} [Nonempty V]
    (hT : G.IsTree) : ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = G.diam := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
  exact ⟨u, v, p, hp, hlen.trans huv⟩

/-- The diameter of a finite tree equals the supremum of lengths of paths in it. -/
theorem diam_eq_sSup_path_length {V : Type*} {G : SimpleGraph V} [Finite V] (hT : G.IsTree) :
    G.diam = sSup {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k} := by
  have : Nonempty V := hT.connected.nonempty
  let S : Set ℕ := {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k}
  have hne : S.Nonempty :=
    ⟨0, Classical.arbitrary V, Classical.arbitrary V, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hbdd : BddAbove S := ⟨G.diam, fun k ⟨u, v, p, hp, hk⟩ ↦ hk ▸ isPath_length_le_diam hT hp⟩
  apply le_antisymm
  · obtain ⟨u, v, p, hp, hlen⟩ := exists_isPath_length_eq_diam hT
    exact le_csSup hbdd ⟨u, v, p, hp, hlen⟩
  · exact csSup_le hne fun k ⟨u, v, p, hp, hk⟩ ↦ hk ▸ isPath_length_le_diam hT hp

end IsTree

end SimpleGraph

/-! ### Multiplicative and additive $m$-graphs -/

namespace Group

/-- The $m$-graph of a multiplicative group `G`: distinct elements `u` and `v` are adjacent if
and only if `u ^ m = v` or `v ^ m = u`. -/
def mGraph (G : Type*) [Group G] (m : ℕ) : SimpleGraph G :=
  SimpleGraph.orbitGraph (· ^ m)

/-- Definitional expansion of `Group.mGraph`. -/
lemma mGraph_def (G : Type*) [Group G] (m : ℕ) :
    mGraph G m = SimpleGraph.orbitGraph (· ^ m) := rfl

@[simp, grind =]
theorem mGraph_adj {G : Type*} [Group G] (m : ℕ) {u v : G} :
    (mGraph G m).Adj u v ↔ u ≠ v ∧ (u ^ m = v ∨ v ^ m = u) :=
  Iff.rfl

/-- Adjacency to `1` on the left in `Group.mGraph G m` characterizes nontrivial `m`-torsion. -/
theorem mGraph_one_adj {G : Type*} [Group G] (m : ℕ) {v : G} :
    (mGraph G m).Adj 1 v ↔ v ≠ 1 ∧ v ^ m = 1 := by
  rw [mGraph_adj, one_pow, ne_comm]
  constructor
  · rintro ⟨hv, rfl | h⟩
    · exact absurd rfl hv
    · exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, Or.inr h⟩

/-- Adjacency to `1` on the right in `Group.mGraph G m` characterizes nontrivial `m`-torsion. -/
theorem mGraph_adj_one {G : Type*} [Group G] (m : ℕ) {u : G} :
    (mGraph G m).Adj u 1 ↔ u ≠ 1 ∧ u ^ m = 1 := by
  rw [SimpleGraph.adj_comm, mGraph_one_adj]

/-- A group isomorphism induces a graph isomorphism between the corresponding $m$-graphs. -/
def MulEquiv.mGraphIso {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (m : ℕ) :
    mGraph G m ≃g mGraph G' m :=
  SimpleGraph.Equiv.orbitGraphIso e.toEquiv (fun x ↦ map_pow e x m)

@[simp]
theorem MulEquiv.mGraphIso_apply {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (m : ℕ) (x : G) :
    MulEquiv.mGraphIso e m x = e x := rfl

@[simp]
theorem MulEquiv.mGraphIso_symm_apply {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (m : ℕ) (y : G') :
    (MulEquiv.mGraphIso e m).symm y = e.symm y := rfl

end Group

namespace AddGroup

/-- The $m$-graph of an additive group `H`: distinct elements `u` and `v` are adjacent if and
only if `m • u = v` or `m • v = u`. -/
def mGraph (H : Type*) [AddGroup H] (m : ℕ) : SimpleGraph H :=
  SimpleGraph.orbitGraph (m • ·)

/-- Definitional expansion of `AddGroup.mGraph`. -/
lemma mGraph_def (H : Type*) [AddGroup H] (m : ℕ) :
    mGraph H m = SimpleGraph.orbitGraph (m • ·) := rfl

@[simp, grind =]
theorem mGraph_adj {H : Type*} [AddGroup H] (m : ℕ) {u v : H} :
    (mGraph H m).Adj u v ↔ u ≠ v ∧ (m • u = v ∨ m • v = u) :=
  Iff.rfl

/-- Adjacency to `0` on the left in `AddGroup.mGraph H m` characterizes nontrivial `m`-torsion. -/
theorem mGraph_zero_adj {H : Type*} [AddGroup H] (m : ℕ) {v : H} :
    (mGraph H m).Adj 0 v ↔ v ≠ 0 ∧ m • v = 0 := by
  rw [mGraph_adj, smul_zero, ne_comm]
  constructor
  · rintro ⟨hv, rfl | h⟩
    · exact absurd rfl hv
    · exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, Or.inr h⟩

/-- Adjacency to `0` on the right in `AddGroup.mGraph H m` characterizes nontrivial `m`-torsion. -/
theorem mGraph_adj_zero {H : Type*} [AddGroup H] (m : ℕ) {u : H} :
    (mGraph H m).Adj u 0 ↔ u ≠ 0 ∧ m • u = 0 := by
  rw [SimpleGraph.adj_comm, mGraph_zero_adj]

/-- An additive group isomorphism induces a graph isomorphism between the corresponding
$m$-graphs. -/
def AddEquiv.mGraphIso {H H' : Type*} [AddGroup H] [AddGroup H'] (e : H ≃+ H') (m : ℕ) :
    mGraph H m ≃g mGraph H' m :=
  SimpleGraph.Equiv.orbitGraphIso e.toEquiv (fun x ↦ map_nsmul e m x)

@[simp]
theorem AddEquiv.mGraphIso_apply {H H' : Type*} [AddGroup H] [AddGroup H'] (e : H ≃+ H')
    (m : ℕ) (x : H) :
    AddEquiv.mGraphIso e m x = e x := rfl

@[simp]
theorem AddEquiv.mGraphIso_symm_apply {H H' : Type*} [AddGroup H] [AddGroup H'] (e : H ≃+ H')
    (m : ℕ) (y : H') :
    (AddEquiv.mGraphIso e m).symm y = e.symm y := rfl

/-- The canonical graph isomorphism from the additive $m$-graph of `H` to the multiplicative
$m$-graph of `Multiplicative H`. -/
def mGraphIsoMultiplicative (H : Type*) [AddGroup H] (m : ℕ) :
    mGraph H m ≃g Group.mGraph (Multiplicative H) m :=
  SimpleGraph.Equiv.orbitGraphIso Multiplicative.ofAdd (fun x ↦ ofAdd_nsmul m x)

@[simp]
theorem mGraphIsoMultiplicative_apply (H : Type*) [AddGroup H] (m : ℕ) (x : H) :
    mGraphIsoMultiplicative H m x = Multiplicative.ofAdd x := rfl

@[simp]
theorem mGraphIsoMultiplicative_symm_apply (H : Type*) [AddGroup H] (m : ℕ)
    (y : Multiplicative H) :
    (mGraphIsoMultiplicative H m).symm y = Multiplicative.toAdd y := rfl

end AddGroup

namespace Group

/-- The canonical graph isomorphism from the multiplicative $m$-graph of `G` to the additive
$m$-graph of `Additive G`. -/
def mGraphIsoAdditive (G : Type*) [Group G] (m : ℕ) :
    mGraph G m ≃g AddGroup.mGraph (Additive G) m :=
  SimpleGraph.Equiv.orbitGraphIso Additive.ofMul (fun x ↦ ofMul_pow m x)

@[simp]
theorem mGraphIsoAdditive_apply (G : Type*) [Group G] (m : ℕ) (x : G) :
    mGraphIsoAdditive G m x = Additive.ofMul x := rfl

@[simp]
theorem mGraphIsoAdditive_symm_apply (G : Type*) [Group G] (m : ℕ) (y : Additive G) :
    (mGraphIsoAdditive G m).symm y = Additive.toMul y := rfl

end Group

namespace ZMod

/-- Adjacency in `AddGroup.mGraph (ZMod n) m` written with modular multiplication. -/
theorem mGraph_adj (m n : ℕ) {u v : ZMod n} :
    (AddGroup.mGraph (ZMod n) m).Adj u v ↔
      u ≠ v ∧ ((m : ZMod n) * u = v ∨ (m : ZMod n) * v = u) := by
  simp [AddGroup.mGraph_adj, nsmul_eq_mul]

end ZMod

namespace AddCommGroup

/-- The `(d_1, ..., d_r)`-product graph on `∀ j : Fin r, ZMod (n j)`: distinct vertices `u` and
`v` are adjacent if and only if applying `d j • ·` coordinatewise maps `u` to `v` or `v` to `u`. -/
def prodMGraph {r : ℕ} (n d : Fin r → ℕ) : SimpleGraph (∀ j : Fin r, ZMod (n j)) :=
  SimpleGraph.orbitGraph (fun x j ↦ d j • x j)

/-- Definitional expansion of `AddCommGroup.prodMGraph`. -/
lemma prodMGraph_def {r : ℕ} (n d : Fin r → ℕ) :
    prodMGraph n d = SimpleGraph.orbitGraph (fun x j ↦ d j • x j) := rfl

@[simp, grind =]
theorem prodMGraph_adj {r : ℕ} (n d : Fin r → ℕ) {u v : ∀ j : Fin r, ZMod (n j)} :
    (prodMGraph n d).Adj u v ↔
      u ≠ v ∧ ((∀ j, d j • u j = v j) ∨ (∀ j, d j • v j = u j)) := by
  simp [prodMGraph_def, funext_iff]

/-- Adjacency to `0` on the left in `AddCommGroup.prodMGraph n d`. -/
theorem prodMGraph_zero_adj {r : ℕ} (n d : Fin r → ℕ) {v : ∀ j : Fin r, ZMod (n j)} :
    (prodMGraph n d).Adj 0 v ↔ v ≠ 0 ∧ ∀ j, d j • v j = 0 := by
  rw [prodMGraph_adj, ne_comm]
  constructor
  · rintro ⟨hv, h0 | h⟩
    · exfalso
      apply hv
      ext j
      simpa using (h0 j).symm
    · exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, Or.inr h⟩

/-- Adjacency to `0` on the right in `AddCommGroup.prodMGraph n d`. -/
theorem prodMGraph_adj_zero {r : ℕ} (n d : Fin r → ℕ) {u : ∀ j : Fin r, ZMod (n j)} :
    (prodMGraph n d).Adj u 0 ↔ u ≠ 0 ∧ ∀ j, d j • u j = 0 := by
  rw [SimpleGraph.adj_comm, prodMGraph_zero_adj]

/-- When all scaling parameters `d j` equal `m`, `prodMGraph n d` coincides with the additive
$m$-graph of `∀ j : Fin r, ZMod (n j)`. -/
theorem prodMGraph_eq_mGraph_of_const {r : ℕ} {n d : Fin r → ℕ} {m : ℕ} (hd : ∀ j, d j = m) :
    prodMGraph n d = AddGroup.mGraph (∀ j : Fin r, ZMod (n j)) m := by
  ext u v
  simp [prodMGraph_adj, AddGroup.mGraph_adj, funext_iff, hd]

/-- Two-coordinate identification between `AddCommGroup.prodMGraph ![n₁, n₂] ![d₁, d₂]` and the
orbit graph on `ZMod n₁ × ZMod n₂`. -/
def prodMGraphFinTwoIso (n₁ n₂ d₁ d₂ : ℕ) :
    prodMGraph ![n₁, n₂] ![d₁, d₂] ≃g
      SimpleGraph.orbitGraph (fun x : ZMod n₁ × ZMod n₂ ↦ (d₁ • x.1, d₂ • x.2)) :=
  SimpleGraph.Equiv.orbitGraphIso
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p j ↦ match j with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
      left_inv := fun x ↦ by
        ext j
        fin_cases j <;> rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ rfl)

@[simp]
theorem prodMGraphFinTwoIso_apply (n₁ n₂ d₁ d₂ : ℕ) (x : ∀ j : Fin 2, ZMod (![n₁, n₂] j)) :
    prodMGraphFinTwoIso n₁ n₂ d₁ d₂ x = (x 0, x 1) := rfl

@[simp]
theorem prodMGraphFinTwoIso_symm_apply (n₁ n₂ d₁ d₂ : ℕ) (p : ZMod n₁ × ZMod n₂) :
    (prodMGraphFinTwoIso n₁ n₂ d₁ d₂).symm p =
      (fun j ↦ match j with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2) := rfl

end AddCommGroup

/-! ### Section 2: Connectedness criteria and linear congruences -/

namespace AddGroup

/-- Every orbit under `m • ·` in a finite additive group `H` reaches `0` whenever every prime
dividing `Nat.card H` divides `m`. -/
theorem exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (H : Type*) [AddCommGroup H] [Finite H]
    (m : ℕ) (hm : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∣ m) (x : H) :
    ∃ r : ℕ, ((m • ·)^[r]) x = 0 := by
  have hiter : ∀ (r : ℕ) (y : H), ((m • ·)^[r]) y = (m ^ r) • y := by
    intro r
    induction r with
    | zero =>
      intro y
      simp
    | succ r ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, ← mul_smul, pow_succ']
  refine ⟨addOrderOf x, ?_⟩
  rw [hiter, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  have hd_dvd : addOrderOf x ∣ Nat.card H := addOrderOf_dvd_natCard x
  have hd_pos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hd_dvd Nat.card_pos
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [zero_pow hd_pos.ne']
    exact dvd_zero _
  · refine (Nat.dvd_iff_prime_pow_dvd_dvd (m ^ addOrderOf x) (addOrderOf x)).mpr ?_
    intro p k hp hpk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hp_dvd_d : p ∣ addOrderOf x := (dvd_pow_self p hk0).trans hpk
      have hp_dvd_m : p ∣ m := hm p hp (hp_dvd_d.trans hd_dvd)
      have hkd : k ≤ addOrderOf x := by
        have hlt : k < p ^ k := Nat.lt_pow_self hp.one_lt
        exact hlt.le.trans (Nat.le_of_dvd hd_pos hpk)
      exact (pow_dvd_pow_of_dvd hp_dvd_m k).trans (pow_dvd_pow m hkd)

/-- For a finite additive abelian group `H`, `m-G(H)` is connected if and only if every prime
dividing `Nat.card H` divides `m`. -/
theorem connected_mGraph_iff_forall_prime_dvd (H : Type*) [AddCommGroup H] [Finite H] (m : ℕ) :
    (mGraph H m).Connected ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∣ m := by
  constructor
  · intro hconn p hp hpH
    by_contra hpm
    set n := Nat.card H
    have hn_pos : 0 < n := Nat.card_pos
    set q := ordCompl[p] n
    have hnq : ordProj[p] n * q = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hnq_not_dvd : ¬ p ∣ q := Nat.not_dvd_ordCompl hp hn_pos.ne'
    have hcop_pow : (ordProj[p] n).Coprime m :=
      (hp.coprime_iff_not_dvd.mpr hpm).pow_left _
    have hinv : ∀ x : H, q • (m • x) = 0 ↔ q • x = 0 := by
      intro x
      rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, ← addOrderOf_dvd_iff_nsmul_eq_zero]
      constructor
      · intro hqm
        have hdn : addOrderOf x ∣ ordProj[p] n * q := hnq.symm ▸ addOrderOf_dvd_natCard x
        have hdqm : addOrderOf x ∣ m * q := by rwa [mul_comm]
        have hgcd : addOrderOf x ∣ Nat.gcd (ordProj[p] n * q) (m * q) := Nat.dvd_gcd hdn hdqm
        rwa [Nat.gcd_mul_right, hcop_pow.gcd_eq_one, one_mul] at hgcd
      · exact fun hq ↦ hq.trans (dvd_mul_right q m)
    have hwalk : ∀ {u v : H}, (mGraph H m).Walk u v → (q • u = 0 ↔ q • v = 0) := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons a b c hab _ ih =>
        have hab' : q • a = 0 ↔ q • b = 0 := by
          rcases hab with ⟨_, rfl | rfl⟩
          · exact (hinv a).symm
          · exact hinv b
        exact hab'.trans ih
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' p hpH
    obtain ⟨w⟩ := hconn 0 a
    have hqa : q • a = 0 := (hwalk w).mp (smul_zero q)
    have hpa : p ∣ q := by
      rw [← ha]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqa
    exact hnq_not_dvd hpa
  · intro hm
    exact SimpleGraph.orbitGraph_connected_of_forall_iterate (m • ·) 0
      (exists_iterate_nsmul_eq_zero_of_forall_prime_dvd H m hm)

/-- For a finite additive abelian group `H`, `m-G(H)` is connected if and only if every prime
dividing `Nat.card H` divides `Nat.gcd m (Nat.card H)`. -/
theorem connected_mGraph_iff (H : Type*) [AddCommGroup H] [Finite H] (m : ℕ) :
    (mGraph H m).Connected ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∣ Nat.gcd m (Nat.card H) := by
  rw [connected_mGraph_iff_forall_prime_dvd]
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
  constructor
  · intro h hpH
    exact Nat.dvd_gcd (h hpH) hpH
  · intro h hpH
    exact (h hpH).trans (Nat.gcd_dvd_left m (Nat.card H))

/-- For a finite additive abelian group `H` of squarefree order `Nat.card H` and `1 < m`,
`m-G(H)` is connected if and only if `m` is a positive multiple of `Nat.card H`. -/
theorem connected_mGraph_iff_exists_mul_of_squarefree (H : Type*) [AddCommGroup H] [Finite H]
    (hsq : Squarefree (Nat.card H)) {m : ℕ} (hm : 1 < m) :
    (mGraph H m).Connected ↔ ∃ f ≥ 1, m = f * Nat.card H := by
  rw [connected_mGraph_iff_forall_prime_dvd]
  constructor
  · intro h
    have hdvd : Nat.card H ∣ m := by
      refine (Nat.dvd_iff_prime_pow_dvd_dvd m (Nat.card H)).mpr ?_
      intro p k hp hpk
      rcases k with _ | _ | k
      · simp
      · simpa using h p hp (by simpa using hpk)
      · exfalso
        have hsqp : p * p ∣ Nat.card H := by
          rw [← sq]
          exact (pow_dvd_pow p (Nat.le_add_left 2 k)).trans hpk
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hsqp
    obtain ⟨f, rfl⟩ := hdvd
    refine ⟨f, ?_, mul_comm (Nat.card H) f⟩
    rcases eq_or_ne f 0 with rfl | hf0
    · simp at hm
    · exact Nat.pos_of_ne_zero hf0
  · rintro ⟨f, _, rfl⟩ p _ hpH
    exact dvd_mul_of_dvd_right hpH f

/-- The $2$-graph `2-G(ZMod 4)` is a tree. -/
theorem isTree_mGraph_zmod_four_two : (mGraph (ZMod 4) 2).IsTree := by
  refine SimpleGraph.orbitGraph_isTree_of_forall_iterate (2 • ·) 0 ?_ (smul_zero 2)
  intro x
  refine ⟨2, ?_⟩
  fin_cases x <;> decide

/-- The $2$-graph `2-G(ZMod 4)` is connected. -/
theorem connected_mGraph_zmod_four_two : (mGraph (ZMod 4) 2).Connected :=
  isTree_mGraph_zmod_four_two.connected

/-- The $2$-graph `2-G(ZMod 6)` is not connected. -/
theorem not_connected_mGraph_zmod_six_two : ¬ (mGraph (ZMod 6) 2).Connected := by
  intro h
  have h3 := (connected_mGraph_iff_forall_prime_dvd (ZMod 6) 2).mp h 3 Nat.prime_three
    (by rw [Nat.card_zmod]; decide)
  omega

/-- The $24$-graph `24-G(ZMod 6)` is connected. -/
theorem connected_mGraph_zmod_six_24 : (mGraph (ZMod 6) 24).Connected := by
  have hsq6 : Squarefree (Nat.card (ZMod 6)) := by
    rw [Nat.card_zmod, Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hle : p * p ≤ 6 := Nat.le_of_dvd (by decide) hpp
    have hp_lt : p < 3 := by
      by_contra! h3
      have h9 : 3 * 3 ≤ p * p := Nat.mul_le_mul h3 h3
      omega
    have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    revert hpp
    decide
  exact (connected_mGraph_iff_exists_mul_of_squarefree (ZMod 6) hsq6 (by decide)).mpr
    ⟨4, by decide, by rw [Nat.card_zmod]⟩

/-- Absence of nonzero fixed points of `m • ·` in an additive abelian group when every prime
dividing `Nat.card H` divides `m`. -/
theorem nsmul_ne_self_of_forall_prime_dvd {H : Type*} [AddCommGroup H] {m : ℕ}
    (hm : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∣ m) {a : H} (ha : a ≠ 0) : m • a ≠ a := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using ha.symm
  · intro hma
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hsub : (m - 1) • a = 0 := by
      have hadd : (m - 1) • a + a = 0 + a := by
        calc (m - 1) • a + a = (m - 1) • a + 1 • a := by rw [one_smul]
        _ = m • a := by rw [← add_smul, Nat.sub_add_cancel hm1]
        _ = 0 + a := by rw [hma, zero_add]
      exact add_right_cancel hadd
    have hd_dvd_m1 : addOrderOf a ∣ m - 1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
    have hd_dvd_card : addOrderOf a ∣ Nat.card H := addOrderOf_dvd_natCard a
    have hd_ne_one : addOrderOf a ≠ 1 := by
      intro h1
      have hsmul : addOrderOf a • a = 0 := addOrderOf_nsmul_eq_zero a
      rw [h1, one_smul] at hsmul
      exact ha hsmul
    let p := (addOrderOf a).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hd_ne_one
    have hp_dvd_d : p ∣ addOrderOf a := Nat.minFac_dvd (addOrderOf a)
    have hp_dvd_m : p ∣ m := hm p hp_prime (hp_dvd_d.trans hd_dvd_card)
    have hp_dvd_m1 : p ∣ m - 1 := hp_dvd_d.trans hd_dvd_m1
    have hp_dvd_one : p ∣ 1 := by
      have hsub_dvd := Nat.dvd_sub hp_dvd_m hp_dvd_m1
      rwa [Nat.sub_sub_self hm1] at hsub_dvd
    exact hp_prime.not_dvd_one hp_dvd_one

end AddGroup

namespace Group

/-- For a finite multiplicative commutative group `G`, `m-G(G)` is connected if and only if every
prime dividing `Nat.card G` divides `Nat.gcd m (Nat.card G)`. -/
theorem connected_mGraph_iff (G : Type*) [CommGroup G] [Finite G] (m : ℕ) :
    (mGraph G m).Connected ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ Nat.gcd m (Nat.card G) := by
  rw [(mGraphIsoAdditive G m).connected_iff, AddGroup.connected_mGraph_iff,
    Nat.card_congr Additive.ofMul.symm]

/-- For a finite multiplicative commutative group `G`, `m-G(G)` is connected if and only if every
prime dividing `Nat.card G` divides `m`. -/
theorem connected_mGraph_iff_forall_prime_dvd (G : Type*) [CommGroup G] [Finite G] (m : ℕ) :
    (mGraph G m).Connected ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ m := by
  rw [(mGraphIsoAdditive G m).connected_iff, AddGroup.connected_mGraph_iff_forall_prime_dvd,
    Nat.card_congr Additive.ofMul.symm]

/-- For a finite multiplicative commutative group `G` of squarefree order `Nat.card G` and `1 < m`,
`m-G(G)` is connected if and only if `m` is a positive multiple of `Nat.card G`. -/
theorem connected_mGraph_iff_exists_mul_of_squarefree (G : Type*) [CommGroup G] [Finite G]
    (hsq : Squarefree (Nat.card G)) {m : ℕ} (hm : 1 < m) :
    (mGraph G m).Connected ↔ ∃ f ≥ 1, m = f * Nat.card G := by
  have hcard : Nat.card (Additive G) = Nat.card G := Nat.card_congr Additive.ofMul.symm
  rw [(mGraphIsoAdditive G m).connected_iff,
    AddGroup.connected_mGraph_iff_exists_mul_of_squarefree (Additive G) (hcard.symm ▸ hsq) hm,
    hcard]

end Group

namespace ZMod

open _root_.ZMod

/-- Linear congruence solvability: `(m : ZMod n) * x = a` has a solution in `ZMod n` if and only
if `Nat.gcd m n` divides `a.val`. -/
theorem exists_mul_eq_iff (m n : ℕ) (a : ZMod n) :
    (∃ x : ZMod n, (m : ZMod n) * x = a) ↔ Nat.gcd m n ∣ a.val := by
  rcases eq_or_ne n 0 with rfl | hn0
  · let a' : ℤ := a
    rw [Nat.gcd_zero_right, show (a : ZMod 0).val = a'.natAbs from rfl, ← Int.natCast_dvd]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
  · have : NeZero n := ⟨hn0⟩
    constructor
    · rintro ⟨x, rfl⟩
      have hgn : Nat.gcd m n ∣ n := Nat.gcd_dvd_right m n
      have hgm : Nat.gcd m n ∣ m := Nat.gcd_dvd_left m n
      have hzero : castHom hgn (ZMod (Nat.gcd m n)) ((m : ZMod n) * x) = 0 := by
        rw [map_mul, map_natCast, (natCast_eq_zero_iff m (Nat.gcd m n)).mpr hgm, zero_mul]
      rwa [castHom_apply, cast_eq_val, natCast_eq_zero_iff] at hzero
    · rintro ⟨k, hk⟩
      refine ⟨(k : ZMod n) * (Nat.gcdA m n : ZMod n), ?_⟩
      have hbez : (Nat.gcd m n : ZMod n) = (m : ZMod n) * (Nat.gcdA m n : ZMod n) := by
        have h := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab m n)
        simpa [natCast_self] using h
      calc
        (m : ZMod n) * ((k : ZMod n) * (Nat.gcdA m n : ZMod n))
          = (k : ZMod n) * ((m : ZMod n) * (Nat.gcdA m n : ZMod n)) := by ring
        _ = (k : ZMod n) * (Nat.gcd m n : ZMod n) := by rw [← hbez]
        _ = ((Nat.gcd m n * k : ℕ) : ZMod n) := by push_cast; ring
        _ = (a.val : ZMod n) := by rw [← hk]
        _ = a := natCast_zmod_val a

/-- For `0 < n` and `Nat.gcd m n ∣ a.val`, the number of solutions to `(m : ZMod n) * x = a` in
`ZMod n` equals `Nat.gcd m n`. -/
theorem natCard_mul_eq {m n : ℕ} (hn : 0 < n) {a : ZMod n} (ha : Nat.gcd m n ∣ a.val) :
    Nat.card {x : ZMod n // (m : ZMod n) * x = a} = Nat.gcd m n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x₀, hx₀⟩ := (exists_mul_eq_iff m n a).mpr ha
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hn
  have : NeZero g := ⟨hg_pos.ne'⟩
  set m' := m / g
  set n' := n / g
  have hm' : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn' : g * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hn'_pos : 0 < n' := by
    by_contra h
    have hn'0 : n' = 0 := Nat.eq_zero_of_not_pos h
    rw [hn'0, mul_zero] at hn'
    exact hn.ne' hn'.symm
  have : NeZero n' := ⟨hn'_pos.ne'⟩
  have hcop : m'.Coprime n' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_iff : ∀ k : ℕ, n ∣ m * k ↔ n ∣ g * k := by
    intro k
    rw [← hm', ← hn', mul_assoc, mul_dvd_mul_iff_left hg_pos.ne',
      mul_dvd_mul_iff_left hg_pos.ne']
    exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ h.trans (dvd_mul_left k m')⟩
  have hker_iff : ∀ y : ZMod n, (m : ZMod n) * y = 0 ↔ (g : ZMod n) * y = 0 := by
    intro y
    conv_lhs => rw [← natCast_zmod_val y, ← Nat.cast_mul, natCast_eq_zero_iff]
    conv_rhs => rw [← natCast_zmod_val y, ← Nat.cast_mul, natCast_eq_zero_iff]
    exact hdvd_iff y.val
  let eShift : {x : ZMod n // (m : ZMod n) * x = a} ≃ {y : ZMod n // (m : ZMod n) * y = 0} :=
    { toFun := fun x ↦ ⟨x.1 - x₀, by rw [mul_sub, x.2, hx₀, sub_self]⟩
      invFun := fun y ↦ ⟨y.1 + x₀, by rw [mul_add, y.2, hx₀, zero_add]⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 x₀) }
  let eKer : {y : ZMod n // (m : ZMod n) * y = 0} ≃
      AddSubgroup.torsionBy (ZMod (g * n')) (g : ℤ) :=
    { toFun := fun y ↦ ⟨ringEquivCongr hn'.symm y.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_eq_mul,
          ← map_natCast (ringEquivCongr hn'.symm) g, ← map_mul,
          (hker_iff y.1).mp y.2, map_zero]⟩
      invFun := fun y ↦ ⟨ringEquivCongr hn' y.1, by
        apply (hker_iff _).mpr
        have hy : g • (y : ZMod (g * n')) = 0 :=
          congrArg Subtype.val (AddSubgroup.torsionBy.nsmul y)
        rw [nsmul_eq_mul] at hy
        have hmap := congrArg (ringEquivCongr hn') hy
        simpa only [map_mul, map_natCast, map_zero] using hmap⟩
      left_inv := fun y ↦ Subtype.ext
        ((ringEquivCongr_ringEquivCongr_apply hn'.symm hn' y.1).trans
          (ringEquivCongr_refl_apply y.1))
      right_inv := fun y ↦ Subtype.ext
        ((ringEquivCongr_ringEquivCongr_apply hn' hn'.symm y.1).trans
          (ringEquivCongr_refl_apply y.1)) }
  have eTotal : {x : ZMod n // (m : ZMod n) * x = a} ≃ ZMod g :=
    eShift.trans (eKer.trans (TauCeti.zmodTorsionByEquiv g n').symm.toEquiv)
  rw [Nat.card_congr eTotal, Nat.card_zmod]

/-- If every prime dividing `n` divides `m`, then `m • a ≠ a` for every nonzero `a : ZMod n`. -/
theorem nsmul_ne_self_of_forall_prime_dvd {m n : ℕ} (hm : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m)
    {a : ZMod n} (ha : a ≠ 0) : m • a ≠ a :=
  AddGroup.nsmul_ne_self_of_forall_prime_dvd (by rwa [Nat.card_zmod]) ha

end ZMod

end Papers.arxiv_2601_10830
