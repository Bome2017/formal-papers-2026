module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist

/-!
# Impacted Buildings, Basin Filtrations, and Ways Out

This module formalizes the foundational definitions and tree-geometry results from Section 2 of
Malors Espinosa and Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$*
(`arXiv:2601.08365v1`), on a simple graph `G : SimpleGraph V` under standard Lean axioms:

1. **Tree path and gate lemmas** (`isTree_length_eq_dist`,
   `isTree_dist_eq_add_of_mem_support`, `isTree_mem_support_iff_dist_eq_add`,
   `mem_of_connected_induce_of_isPath`, `gate_of_connected_induce`).
2. **Impacted buildings and gate projection** (`ImpactedBuilding`,
   `ImpactedBuilding.basinProj`, `ImpactedBuilding.existsUnique_basinProj`,
   `ImpactedBuilding.dist_eq_dist_basinProj_add_dist`): trees in which every vertex has at least
   two distinct neighbors, equipped with a connected induced `basin` ($\mathscr{P}$).
3. **Basin filtration, layers, and vertex height** (`ImpactedBuilding.basinAt`,
   `ImpactedBuilding.layer`, `ImpactedBuilding.height`,
   `ImpactedBuilding.induce_basinAt_connected`, `ImpactedBuilding.existsUnique_mem_layer`).
4. **Ways out** (`ImpactedBuilding.WayOut`, `ImpactedBuilding.WayOut.ofRay`,
   `ImpactedBuilding.WayOut.exists_of_adj_notMem`,
   `ImpactedBuilding.WayOut.dist_vertex_succ_eq_add_one`): half-apartments exiting the basin.

## Source correspondence

Corresponds to Definitions `\label{def: impacted building}`, and `\label{def: way out}` of
Section 2 of
`arXiv:2601.08365v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08365

open SimpleGraph
open scoped Function

section TreeHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- In a tree, the length of any simple path equals the graph distance between its endpoints. -/
theorem isTree_length_eq_dist (hG : G.IsTree) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length = G.dist u v := by
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist u v
  rw [(hG.existsUnique_path u v).unique hp hq, hlen]

/-- In a tree, graph distance is additive along any vertex in the support of a simple path. -/
theorem isTree_dist_eq_add_of_mem_support (hG : G.IsTree) {u v z : V} {p : G.Walk u v}
    (hp : p.IsPath) (hz : z ∈ p.support) : G.dist u v = G.dist u z + G.dist z v := by
  classical
  have hsplit := p.take_spec hz
  have hp₁ : (p.takeUntil z hz).IsPath := (hsplit ▸ hp).of_append_left
  have hp₂ : (p.dropUntil z hz).IsPath := (hsplit ▸ hp).of_append_right
  have hlen : p.length = (p.takeUntil z hz).length + (p.dropUntil z hz).length := by
    rw [← Walk.length_append, hsplit]
  rw [← isTree_length_eq_dist hG hp, hlen, isTree_length_eq_dist hG hp₁,
    isTree_length_eq_dist hG hp₂]

/-- In a tree, `z` lies on the unique path from `u` to `v` iff
`G.dist u v = G.dist u z + G.dist z v`. -/
theorem isTree_mem_support_iff_dist_eq_add (hG : G.IsTree) {u v z : V} {p : G.Walk u v}
    (hp : p.IsPath) : z ∈ p.support ↔ G.dist u v = G.dist u z + G.dist z v := by
  refine ⟨isTree_dist_eq_add_of_mem_support hG hp, fun hdist ↦ ?_⟩
  obtain ⟨p₁, _, hlen₁⟩ := hG.connected.exists_path_of_dist u z
  obtain ⟨p₂, _, hlen₂⟩ := hG.connected.exists_path_of_dist z v
  have happ_len : (p₁.append p₂).length = G.dist u v := by
    rw [Walk.length_append, hlen₁, hlen₂, hdist]
  have happ_path : (p₁.append p₂).IsPath := (p₁.append p₂).isPath_of_length_eq_dist happ_len
  rw [(hG.existsUnique_path u v).unique hp happ_path, Walk.mem_support_append_iff]
  exact .inr p₂.start_mem_support

/-- Any vertex set inducing a connected subgraph of a tree is geodesically convex. -/
theorem mem_of_connected_induce_of_isPath (hG : G.IsTree) {S : Set V}
    (hS : (G.induce S).Connected) {x y : V} (hx : x ∈ S) (hy : y ∈ S) {p : G.Walk x y}
    (hp : p.IsPath) {z : V} (hz : z ∈ p.support) : z ∈ S := by
  obtain ⟨q₀, hq₀⟩ := hS.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  have hmap_supp := Walk.support_map (Embedding.induce S).toHom q₀
  have hq : (q₀.map (Embedding.induce S).toHom : G.Walk x y).IsPath := by
    rw [Walk.isPath_def]; exact hmap_supp.symm ▸ hq₀.support_nodup.map Subtype.val_injective
  have hpq : p = q₀.map (Embedding.induce S).toHom := (hG.existsUnique_path x y).unique hp hq
  have hsupp : p.support = q₀.support.map (Embedding.induce S).toHom := hpq ▸ hmap_supp
  rw [hsupp] at hz; rcases List.mem_map.mp hz with ⟨⟨w, hw⟩, _, rfl⟩; exact hw

/-- Gate identity in a tree: if `u₀ ∈ S` minimizes `G.dist v ·` over a connected induced vertex
set `S`, then `G.dist v u = G.dist v u₀ + G.dist u₀ u` for every `u ∈ S`. -/
theorem gate_of_connected_induce (hG : G.IsTree) {S : Set V} (hS : (G.induce S).Connected)
    {v u₀ u : V} (hu₀ : u₀ ∈ S) (hmin : ∀ w ∈ S, G.dist v u₀ ≤ G.dist v w) (hu : u ∈ S) :
    G.dist v u = G.dist v u₀ + G.dist u₀ u := by
  obtain ⟨p₁, hp₁, hlen₁⟩ := hG.connected.exists_path_of_dist v u₀
  obtain ⟨p₂, hp₂, hlen₂⟩ := hG.connected.exists_path_of_dist u₀ u
  have happ : (p₁.append p₂).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp₁, hp₂.tail, fun z hz₁ hz₂ ↦ ?_⟩
    have hzS : z ∈ S :=
      mem_of_connected_induce_of_isPath hG hS hu₀ hu hp₂ (List.mem_of_mem_tail hz₂)
    have hsplit := isTree_dist_eq_add_of_mem_support hG hp₁ hz₁
    have hle := hmin z hzS
    have hzeq : z = u₀ := hG.connected.dist_eq_zero_iff.mp (by omega)
    subst hzeq
    have hnd := hp₂.support_nodup
    rw [← Walk.cons_tail_support p₂] at hnd
    exact (List.nodup_cons.mp hnd).1 hz₂
  have hlen := isTree_length_eq_dist hG happ
  rw [Walk.length_append, hlen₁, hlen₂] at hlen
  exact hlen.symm

end TreeHelpers

/-! ### 1. Impacted buildings, geodesic convexity, and nearest-point projection -/

/-- An impacted building of Coxeter type $\widetilde{A}_1$ on a simple graph `G`: `G` is a tree in
which every vertex has at least two distinct neighbors (firmness of panels in type
$\widetilde{A}_1$), equipped with a connected induced subcomplex `basin` ($\mathscr{P}$). -/
@[ext]
structure ImpactedBuilding {V : Type*} (G : SimpleGraph V) where
  /-- The underlying building graph `G` is a tree. -/
  isTree : G.IsTree
  /-- Every vertex lies on at least two distinct edges (firmness of panels in type
  $\widetilde{A}_1$). -/
  exists_two_adj : ∀ v : V, ∃ u w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w
  /-- The basin vertex set $\mathscr{P} \subseteq V$. -/
  basin : Set V
  /-- The subgraph induced by `G` on `basin` is connected (and in particular nonempty). -/
  basin_connected : (G.induce basin).Connected

namespace ImpactedBuilding

section BasinProjection

variable {V : Type*} {G : SimpleGraph V}

/-- The ambient graph of an impacted building is connected. -/
theorem connected (B : ImpactedBuilding G) : G.Connected := B.isTree.connected

/-- The ambient graph of an impacted building is acyclic. -/
theorem isAcyclic (B : ImpactedBuilding G) : G.IsAcyclic := B.isTree.isAcyclic

/-- Every vertex of an impacted building has at least one neighbor. -/
theorem neighborSet_nonempty (B : ImpactedBuilding G) (v : V) : (G.neighborSet v).Nonempty :=
  let ⟨u, _, _, hadj, _⟩ := B.exists_two_adj v; ⟨u, hadj⟩

/-- The basin of an impacted building is nonempty. -/
theorem basin_nonempty (B : ImpactedBuilding G) : B.basin.Nonempty :=
  let ⟨⟨x, hx⟩⟩ := B.basin_connected.nonempty; ⟨x, hx⟩

/-- **Geodesic convexity of the basin**: any path in `G` between two vertices of `B.basin` is
contained entirely in `B.basin`. -/
theorem mem_basin_of_mem_support_of_isPath (B : ImpactedBuilding G) {x y : V}
    (hx : x ∈ B.basin) (hy : y ∈ B.basin) {p : G.Walk x y} (hp : p.IsPath) {z : V}
    (hz : z ∈ p.support) : z ∈ B.basin :=
  mem_of_connected_induce_of_isPath B.isTree B.basin_connected hx hy hp hz

/-- **Existence and uniqueness of the nearest-point projection onto `B.basin`**: for every vertex
`v : V`, there is a unique vertex `u ∈ B.basin` minimizing `G.dist v u`. -/
theorem existsUnique_basinProj (B : ImpactedBuilding G) (v : V) :
    ∃! u : V, u ∈ B.basin ∧ ∀ w ∈ B.basin, G.dist v u ≤ G.dist v w := by
  obtain ⟨u₀, hu₀, hmin₀⟩ := Nat.sInf_mem (B.basin_nonempty.image (G.dist v))
  have hmin : ∀ w ∈ B.basin, G.dist v u₀ ≤ G.dist v w := fun w hw ↦
    hmin₀ ▸ Nat.sInf_le ⟨w, hw, rfl⟩
  refine ⟨u₀, ⟨hu₀, hmin⟩, fun u₁ ⟨hu₁, hmin₁⟩ ↦ ?_⟩
  have hgate := gate_of_connected_induce B.isTree B.basin_connected hu₀ hmin hu₁
  have hle := hmin₁ u₀ hu₀
  exact (B.connected.dist_eq_zero_iff.mp (by omega : G.dist u₀ u₁ = 0)).symm

/-- Nearest-point (gate) projection of a vertex `v : V` onto `B.basin`. -/
noncomputable def basinProj (B : ImpactedBuilding G) (v : V) : V :=
  (B.existsUnique_basinProj v).choose

theorem basinProj_def (B : ImpactedBuilding G) (v : V) :
    B.basinProj v = (B.existsUnique_basinProj v).choose := by rfl
@[simp, grind ←] theorem basinProj_mem (B : ImpactedBuilding G) (v : V) :
    B.basinProj v ∈ B.basin := ((B.existsUnique_basinProj v).choose_spec.1).1
theorem dist_basinProj_le (B : ImpactedBuilding G) {v u : V} (hu : u ∈ B.basin) :
    G.dist v (B.basinProj v) ≤ G.dist v u := ((B.existsUnique_basinProj v).choose_spec.1).2 u hu
theorem basinProj_eq_iff (B : ImpactedBuilding G) {v u : V} :
    B.basinProj v = u ↔ u ∈ B.basin ∧ ∀ w ∈ B.basin, G.dist v u ≤ G.dist v w :=
  ⟨fun h ↦ h ▸ (B.existsUnique_basinProj v).choose_spec.1, fun hu ↦
    ((B.existsUnique_basinProj v).choose_spec.2 u hu).symm⟩

@[simp] theorem basinProj_eq_self_iff (B : ImpactedBuilding G) {v : V} :
    B.basinProj v = v ↔ v ∈ B.basin := by
  rw [B.basinProj_eq_iff]; exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun _ _ ↦ by simp⟩⟩
theorem basinProj_eq_self_of_mem (B : ImpactedBuilding G) {v : V} (hv : v ∈ B.basin) :
    B.basinProj v = v := B.basinProj_eq_self_iff.mpr hv
@[simp, grind =] theorem basinProj_idem (B : ImpactedBuilding G) (v : V) :
    B.basinProj (B.basinProj v) = B.basinProj v := B.basinProj_eq_self_of_mem (B.basinProj_mem v)

/-- **Tree Pythagoras / gate identity for `B.basin`**: for every `v : V` and `u ∈ B.basin`, the
distance from `v` to `u` splits additively through `B.basinProj v`. -/
theorem dist_eq_dist_basinProj_add_dist (B : ImpactedBuilding G) {v u : V} (hu : u ∈ B.basin) :
    G.dist v u = G.dist v (B.basinProj v) + G.dist (B.basinProj v) u :=
  gate_of_connected_induce B.isTree B.basin_connected (B.basinProj_mem v)
    (fun _ hw ↦ B.dist_basinProj_le hw) hu

/-- Every geodesic path from `v` to a vertex `u ∈ B.basin` passes through `B.basinProj v`. -/
theorem basinProj_mem_support_of_isPath (B : ImpactedBuilding G) {v u : V} (hu : u ∈ B.basin)
    {p : G.Walk v u} (hp : p.IsPath) : B.basinProj v ∈ p.support :=
  (isTree_mem_support_iff_dist_eq_add B.isTree hp).mpr (B.dist_eq_dist_basinProj_add_dist hu)

/-- Every vertex along the geodesic path from `v` to `B.basinProj v` has the same basin projection
`B.basinProj v`. -/
theorem basinProj_eq_of_mem_support_of_isPath (B : ImpactedBuilding G) {v z : V}
    {p : G.Walk v (B.basinProj v)} (hp : p.IsPath) (hz : z ∈ p.support) :
    B.basinProj z = B.basinProj v := by
  rw [B.basinProj_eq_iff]
  refine ⟨B.basinProj_mem v, fun w hw ↦ ?_⟩
  have hsplit := isTree_dist_eq_add_of_mem_support B.isTree hp hz
  have hgate := B.dist_eq_dist_basinProj_add_dist (v := v) hw
  have htri : G.dist v w ≤ G.dist v z + G.dist z w := B.connected.dist_triangle
  omega

/-- The geodesic path from `v` to `B.basinProj v` meets `B.basin` exclusively at
`B.basinProj v`. -/
theorem eq_basinProj_of_mem_support_of_isPath (B : ImpactedBuilding G) {v z : V}
    {p : G.Walk v (B.basinProj v)} (hp : p.IsPath) (hz : z ∈ p.support) (hzb : z ∈ B.basin) :
    z = B.basinProj v := by
  have h := B.basinProj_eq_of_mem_support_of_isPath hp hz
  rwa [B.basinProj_eq_self_of_mem hzb] at h

/-- When `v` and `w` project to distinct vertices of `B.basin`, the geodesic between `v` and `w`
decomposes into `v → B.basinProj v`, `B.basinProj v → B.basinProj w`, and `B.basinProj w → w`. -/
theorem dist_eq_of_basinProj_ne (B : ImpactedBuilding G) {v w : V}
    (h : B.basinProj v ≠ B.basinProj w) :
    G.dist v w = G.dist v (B.basinProj v) + G.dist (B.basinProj v) (B.basinProj w) +
      G.dist (B.basinProj w) w := by
  obtain ⟨p₁, hp₁, hlen₁⟩ := B.connected.exists_path_of_dist v (B.basinProj v)
  obtain ⟨p₂, hp₂, hlen₂⟩ := B.connected.exists_path_of_dist (B.basinProj v) (B.basinProj w)
  obtain ⟨p₃, hp₃, hlen₃⟩ := B.connected.exists_path_of_dist w (B.basinProj w)
  have hp₂₃ : (p₂.append p₃.reverse).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp₂, hp₃.reverse.tail, fun z hz₂ hz₃ ↦ ?_⟩
    have hz_mem₃ : z ∈ p₃.support := by simpa using List.mem_of_mem_tail hz₃
    have hz_b := B.mem_basin_of_mem_support_of_isPath (B.basinProj_mem v) (B.basinProj_mem w)
      hp₂ hz₂
    have hzeq := B.eq_basinProj_of_mem_support_of_isPath hp₃ hz_mem₃ hz_b
    subst hzeq
    have hnd := hp₃.reverse.support_nodup
    rw [← Walk.cons_tail_support p₃.reverse] at hnd
    exact (List.nodup_cons.mp hnd).1 hz₃
  have hp₁₂₃ : (p₁.append (p₂.append p₃.reverse)).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp₁, hp₂₃.tail, fun z hz₁ hz₂₃ ↦ ?_⟩
    have hz_proj₁ := B.basinProj_eq_of_mem_support_of_isPath hp₁ hz₁
    rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil p₂),
      List.mem_append] at hz₂₃
    rcases hz₂₃ with hz₂ | hz₃
    · have hz_b := B.mem_basin_of_mem_support_of_isPath (B.basinProj_mem v) (B.basinProj_mem w)
        hp₂ (List.mem_of_mem_tail hz₂)
      have hzeq := B.eq_basinProj_of_mem_support_of_isPath hp₁ hz₁ hz_b
      subst hzeq
      have hnd := hp₂.support_nodup
      rw [← Walk.cons_tail_support p₂] at hnd
      exact (List.nodup_cons.mp hnd).1 hz₂
    · have hz_mem₃ : z ∈ p₃.support := by simpa using List.mem_of_mem_tail hz₃
      exact h (hz_proj₁.symm.trans (B.basinProj_eq_of_mem_support_of_isPath hp₃ hz_mem₃))
  have hlen := isTree_length_eq_dist B.isTree hp₁₂₃
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse, hlen₁, hlen₂, hlen₃,
    G.dist_comm (u := w)] at hlen
  omega

end BasinProjection

/-! ### 2. Basin filtration, layers, and vertex height -/

section FiltrationAndHeight

variable {V : Type*} {G : SimpleGraph V}

/-- Inductive basin filtration $\mathscr{P}_n$. -/
def basinAt (B : ImpactedBuilding G) : ℕ → Set V
  | 0 => B.basin
  | n + 1 => {v : V | ∃ u ∈ B.basinAt n, G.dist v u ≤ 1}

@[simp, grind =] theorem basinAt_zero (B : ImpactedBuilding G) : B.basinAt 0 = B.basin := by rfl
theorem basinAt_succ (B : ImpactedBuilding G) (n : ℕ) :
    B.basinAt (n + 1) = {v : V | ∃ u ∈ B.basinAt n, G.dist v u ≤ 1} := by rfl

/-- Associated layer decomposition $\mathscr{R}_n$. -/
def layer (B : ImpactedBuilding G) : ℕ → Set V
  | 0 => B.basinAt 0
  | n + 1 => B.basinAt (n + 1) \ B.basinAt n

@[simp, grind =] theorem layer_zero (B : ImpactedBuilding G) : B.layer 0 = B.basin := by rfl
theorem layer_succ (B : ImpactedBuilding G) (n : ℕ) :
    B.layer (n + 1) = B.basinAt (n + 1) \ B.basinAt n := by rfl

/-- A vertex `v` belongs to `B.basinAt n` iff its distance to `B.basinProj v` is at most `n`. -/
@[grind =] theorem mem_basinAt_iff_dist_basinProj_le (B : ImpactedBuilding G) {v : V} {n : ℕ} :
    v ∈ B.basinAt n ↔ G.dist v (B.basinProj v) ≤ n := by
  induction n generalizing v with
  | zero =>
    simp only [basinAt_zero, Nat.le_zero, B.connected.dist_eq_zero_iff]
    refine ⟨fun hv ↦ (B.basinProj_eq_self_of_mem hv).symm, fun h ↦ ?_⟩
    rw [h]; exact B.basinProj_mem v
  | succ n ih =>
    simp only [basinAt_succ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, hdvu⟩
      have hud : G.dist u (B.basinProj u) ≤ n := ih.mp hu
      have hle := B.dist_basinProj_le (v := v) (B.basinProj_mem u)
      have htri : G.dist v (B.basinProj u) ≤ G.dist v u + G.dist u (B.basinProj u) :=
        B.connected.dist_triangle
      omega
    · intro hle
      rcases Nat.eq_zero_or_pos (G.dist v (B.basinProj v)) with _ | hpos
      · exact ⟨v, ih.mpr (by omega), by simp⟩
      · obtain ⟨p, hp, hlen⟩ := B.connected.exists_path_of_dist v (B.basinProj v)
        have hnp : ¬ p.Nil := fun hn ↦ by rw [hn.length_eq_zero] at hlen; omega
        have hu_mem : p.snd ∈ p.support := List.mem_of_mem_tail (p.snd_mem_tail_support hnp)
        have hu_proj := B.basinProj_eq_of_mem_support_of_isPath hp hu_mem
        have hlen_tail := isTree_length_eq_dist B.isTree hp.tail
        have hstep := p.length_tail_add_one hnp
        refine ⟨p.snd, ih.mpr ?_, ?_⟩
        · rw [hu_proj]; omega
        · rw [dist_eq_one_iff_adj.mpr (p.adj_snd hnp)]

/-- A vertex `v` belongs to `B.basinAt n` iff it lies at distance `≤ n` from some
`u ∈ B.basin`. -/
theorem mem_basinAt_iff_exists_dist_le (B : ImpactedBuilding G) {v : V} {n : ℕ} :
    v ∈ B.basinAt n ↔ ∃ u ∈ B.basin, G.dist v u ≤ n := by
  rw [B.mem_basinAt_iff_dist_basinProj_le]
  exact ⟨fun h ↦ ⟨B.basinProj v, B.basinProj_mem v, h⟩,
    fun ⟨_, hu, hdu⟩ ↦ (B.dist_basinProj_le hu).trans hdu⟩

/-- The basin filtration `n ↦ B.basinAt n` is monotone increasing. -/
theorem basinAt_mono (B : ImpactedBuilding G) : Monotone B.basinAt := fun _ _ hmn _ hv ↦
  B.mem_basinAt_iff_dist_basinProj_le.mpr ((B.mem_basinAt_iff_dist_basinProj_le.mp hv).trans hmn)

theorem basin_subset_basinAt (B : ImpactedBuilding G) (n : ℕ) : B.basin ⊆ B.basinAt n :=
  B.basinAt_zero ▸ B.basinAt_mono (Nat.zero_le n)

theorem basinAt_nonempty (B : ImpactedBuilding G) (n : ℕ) : (B.basinAt n).Nonempty :=
  B.basin_nonempty.mono (B.basin_subset_basinAt n)

/-- Every stage `B.basinAt n` of the basin filtration induces a connected subgraph of `G`. -/
theorem induce_basinAt_connected (B : ImpactedBuilding G) (n : ℕ) :
    (G.induce (B.basinAt n)).Connected := by
  obtain ⟨x₀, hx₀⟩ := B.basin_nonempty
  have hx₀n : x₀ ∈ B.basinAt n := B.basin_subset_basinAt n hx₀
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x₀, hx₀n⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨p, hp, _⟩ := B.connected.exists_path_of_dist v (B.basinProj v)
  have hp_mem : ∀ z ∈ p.support, z ∈ B.basinAt n := fun z hz ↦ by
    rw [B.mem_basinAt_iff_dist_basinProj_le] at hv ⊢
    rw [B.basinProj_eq_of_mem_support_of_isPath hp hz]
    have hsplit := isTree_dist_eq_add_of_mem_support B.isTree hp hz
    omega
  have hr₁ : (G.induce (B.basinAt n)).Reachable ⟨v, hv⟩
      ⟨B.basinProj v, B.basin_subset_basinAt n (B.basinProj_mem v)⟩ :=
    ⟨(p.induce (B.basinAt n) hp_mem).copy rfl rfl⟩
  have hr₂ : (G.induce (B.basinAt n)).Reachable ⟨x₀, hx₀n⟩
      ⟨B.basinProj v, B.basin_subset_basinAt n (B.basinProj_mem v)⟩ :=
    (B.basin_connected ⟨x₀, hx₀⟩ ⟨B.basinProj v, B.basinProj_mem v⟩).map
      (G.induceHomOfLE (B.basin_subset_basinAt n)).toHom
  exact hr₂.trans hr₁.symm

/-- **Geodesic convexity of `B.basinAt n`**: every path in `G` between two vertices of
`B.basinAt n` lies entirely in `B.basinAt n`. -/
theorem mem_basinAt_of_mem_support_of_isPath (B : ImpactedBuilding G) {n : ℕ} {x y : V}
    (hx : x ∈ B.basinAt n) (hy : y ∈ B.basinAt n) {p : G.Walk x y} (hp : p.IsPath) {z : V}
    (hz : z ∈ p.support) : z ∈ B.basinAt n :=
  mem_of_connected_induce_of_isPath B.isTree (B.induce_basinAt_connected n) hx hy hp hz

/-- Height $h(v)$ of a vertex `v`, defined as the minimal
`n : ℕ` such that `v ∈ B.basinAt n`. -/
noncomputable def height (B : ImpactedBuilding G) (v : V) : ℕ :=
  sInf {n : ℕ | v ∈ B.basinAt n}

theorem height_def (B : ImpactedBuilding G) (v : V) :
    B.height v = sInf {n : ℕ | v ∈ B.basinAt n} := by rfl

/-- The height of `v` equals its graph distance to `B.basinProj v`. -/
@[grind =] theorem height_eq_dist_basinProj (B : ImpactedBuilding G) (v : V) :
    B.height v = G.dist v (B.basinProj v) := by
  have hmem : G.dist v (B.basinProj v) ∈ {n : ℕ | v ∈ B.basinAt n} :=
    B.mem_basinAt_iff_dist_basinProj_le.mpr le_rfl
  exact le_antisymm (Nat.sInf_le hmem)
    (B.mem_basinAt_iff_dist_basinProj_le.mp (Nat.sInf_mem ⟨_, hmem⟩))

@[simp, grind =] theorem mem_basinAt_iff_height_le (B : ImpactedBuilding G) {v : V} {n : ℕ} :
    v ∈ B.basinAt n ↔ B.height v ≤ n := by
  rw [B.mem_basinAt_iff_dist_basinProj_le, B.height_eq_dist_basinProj]
theorem mem_basinAt_height (B : ImpactedBuilding G) (v : V) : v ∈ B.basinAt (B.height v) :=
  B.mem_basinAt_iff_height_le.mpr le_rfl
@[simp] theorem height_eq_zero_iff (B : ImpactedBuilding G) {v : V} :
    B.height v = 0 ↔ v ∈ B.basin := by
  rw [← B.basinAt_zero, B.mem_basinAt_iff_height_le, Nat.le_zero]

@[simp, grind =] theorem mem_layer_iff_height_eq (B : ImpactedBuilding G) {v : V} {n : ℕ} :
    v ∈ B.layer n ↔ B.height v = n := by
  cases n with
  | zero => rw [layer_zero, height_eq_zero_iff]
  | succ n =>
    rw [layer_succ, Set.mem_sdiff, B.mem_basinAt_iff_height_le, B.mem_basinAt_iff_height_le]
    omega
theorem mem_layer_height (B : ImpactedBuilding G) (v : V) : v ∈ B.layer (B.height v) :=
  B.mem_layer_iff_height_eq.mpr rfl

/-- Every vertex belongs to a unique layer `B.layer n`. -/
theorem existsUnique_mem_layer (B : ImpactedBuilding G) (v : V) : ∃! n : ℕ, v ∈ B.layer n :=
  ⟨B.height v, B.mem_layer_height v, fun _ hn ↦ (B.mem_layer_iff_height_eq.mp hn).symm⟩
theorem layer_subset_basinAt (B : ImpactedBuilding G) (n : ℕ) : B.layer n ⊆ B.basinAt n :=
  fun _ hv ↦ B.mem_basinAt_iff_height_le.mpr (B.mem_layer_iff_height_eq.mp hv).le

theorem disjoint_layer_succ_basinAt (B : ImpactedBuilding G) (n : ℕ) :
    Disjoint (B.layer (n + 1)) (B.basinAt n) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [B.mem_layer_iff_height_eq] at hv₁
  rw [B.mem_basinAt_iff_height_le] at hv₂
  omega

theorem layer_succ_union_basinAt (B : ImpactedBuilding G) (n : ℕ) :
    B.layer (n + 1) ∪ B.basinAt n = B.basinAt (n + 1) := by
  ext v
  simp only [Set.mem_union, B.mem_layer_iff_height_eq, B.mem_basinAt_iff_height_le]; omega

/-- The layers `B.layer n` are pairwise disjoint. -/
theorem layer_disjoint (B : ImpactedBuilding G) : Pairwise (Disjoint on B.layer) := by
  intro m n hmn
  change Disjoint (B.layer m) (B.layer n)
  rw [Set.disjoint_left]
  exact fun _ hvm hvn ↦
    hmn ((B.mem_layer_iff_height_eq.mp hvm).symm.trans (B.mem_layer_iff_height_eq.mp hvn))

/-- The union of all layers `B.layer n` covers `V`. -/
theorem iUnion_layer (B : ImpactedBuilding G) : (⋃ n, B.layer n) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun v ↦ Set.mem_iUnion.mpr ⟨B.height v, B.mem_layer_height v⟩

/-- Adjacent vertices differ in height by at most `1`. -/
theorem height_adj_le (B : ImpactedBuilding G) {u v : V} (hadj : G.Adj u v) :
    B.height u ≤ B.height v + 1 := by
  rw [B.height_eq_dist_basinProj, B.height_eq_dist_basinProj]
  have hle := B.dist_basinProj_le (v := u) (B.basinProj_mem v)
  have htri : G.dist u (B.basinProj v) ≤ G.dist u v + G.dist v (B.basinProj v) :=
    B.connected.dist_triangle
  have hd1 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
  omega

end FiltrationAndHeight

/-! ### 3. The Way Out -/

section WayOut

variable {V : Type*} {G : SimpleGraph V}

/-- A **way out** from `vertex 0 ∈ B.basin`: an isometrically embedded
half-apartment `ℕ → V` starting in `B.basin` containing a unique vertex of each height `n : ℕ`. -/
@[ext]
structure WayOut (B : ImpactedBuilding G) where
  /-- The sequence of vertices $\mathcal{O}_0, \mathcal{O}_1, \mathcal{O}_2, \ldots$ along the
  half-apartment. -/
  vertex : ℕ → V
  /-- The boundary vertex $\mathcal{O}_0$ lies in the basin $\mathscr{P}$. -/
  vertex_zero_mem : vertex 0 ∈ B.basin
  /-- The map `vertex : ℕ → V` is an isometric embedding (a half-apartment in `G`). -/
  isometric : ∀ i j : ℕ, G.dist (vertex i) (vertex j) = Nat.dist i j
  /-- For every `n : ℕ`, the half-apartment contains a unique vertex of height `n`. -/
  existsUnique_height : ∀ n : ℕ, ∃! v : V, v ∈ Set.range vertex ∧ B.height v = n

private def walkOfIsometricRay {γ : ℕ → V}
    (hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j) : (n : ℕ) → G.Walk (γ 0) (γ n)
  | 0 => Walk.nil
  | n + 1 => (walkOfIsometricRay hiso n).concat <| by
      rw [← dist_eq_one_iff_adj, hiso n (n + 1), Nat.dist_eq_sub_of_le (Nat.le_succ n)]; omega

private lemma walkOfIsometricRay_length {γ : ℕ → V}
    (hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j) (n : ℕ) :
    (walkOfIsometricRay hiso n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walkOfIsometricRay, ih]

private lemma mem_support_walkOfIsometricRay {γ : ℕ → V}
    (hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j) {n : ℕ} {z : V}
    (hz : z ∈ (walkOfIsometricRay hiso n).support) : ∃ k ≤ n, z = γ k := by
  induction n with
  | zero =>
    simp only [walkOfIsometricRay, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, hz⟩
  | succ n ih =>
    simp only [walkOfIsometricRay, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨k, hk, rfl⟩ := ih hz; exact ⟨k, hk.trans (Nat.le_succ n), rfl⟩
    · exact ⟨n + 1, le_rfl, rfl⟩

/-- Any isometric ray `γ : ℕ → V` with `γ 0 ∈ B.basin` and `γ 1 ∉ B.basin` projects onto `γ 0` at
every step `n : ℕ`. -/
theorem basinProj_of_isometric_ray (B : ImpactedBuilding G) {γ : ℕ → V}
    (hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j) (h0 : γ 0 ∈ B.basin)
    (h1 : γ 1 ∉ B.basin) (n : ℕ) : B.basinProj (γ n) = γ 0 := by
  let p := (walkOfIsometricRay hiso n).reverse
  have hp_len : p.length = G.dist (γ n) (γ 0) := by
    rw [Walk.length_reverse, walkOfIsometricRay_length, hiso n 0, Nat.dist_zero_right]
  have hp : p.IsPath := p.isPath_of_length_eq_dist hp_len
  have hmem : B.basinProj (γ n) ∈ (walkOfIsometricRay hiso n).support := by
    have hmem_rev := B.basinProj_mem_support_of_isPath h0 hp
    rwa [Walk.support_reverse, List.mem_reverse] at hmem_rev
  obtain ⟨k, _, hk_eq⟩ := mem_support_walkOfIsometricRay hiso hmem
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact hk_eq
  · exfalso
    have hk_b : γ k ∈ B.basin := hk_eq ▸ B.basinProj_mem (γ n)
    let q := walkOfIsometricRay hiso k
    have hq_len : q.length = G.dist (γ 0) (γ k) := by
      rw [walkOfIsometricRay_length, hiso 0 k, Nat.dist_zero_left]
    have hq : q.IsPath := q.isPath_of_length_eq_dist hq_len
    have h1_mem : γ 1 ∈ q.support := by
      rw [isTree_mem_support_iff_dist_eq_add B.isTree hq, hiso 0 k, hiso 0 1, hiso 1 k,
        Nat.dist_zero_left, Nat.dist_zero_left, Nat.dist_eq_sub_of_le hk_pos]
      omega
    exact h1 (B.mem_basin_of_mem_support_of_isPath h0 hk_b hq h1_mem)

/-- Any isometric ray `γ : ℕ → V` with `γ 0 ∈ B.basin` and `γ 1 ∉ B.basin` satisfies
`B.height (γ n) = n` for all `n : ℕ`. -/
theorem height_of_isometric_ray (B : ImpactedBuilding G) {γ : ℕ → V}
    (hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j) (h0 : γ 0 ∈ B.basin)
    (h1 : γ 1 ∉ B.basin) (n : ℕ) : B.height (γ n) = n := by
  rw [B.height_eq_dist_basinProj, B.basinProj_of_isometric_ray hiso h0 h1 n, hiso n 0,
    Nat.dist_zero_right]

namespace WayOut

variable {B : ImpactedBuilding G}

/-- Construct a `B.WayOut` from any isometric ray `γ : ℕ → V` starting at `γ 0 ∈ B.basin` whose
first step `γ 1` leaves `B.basin`. -/
def ofRay (B : ImpactedBuilding G) (γ : ℕ → V)
    (hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j) (h0 : γ 0 ∈ B.basin)
    (h1 : γ 1 ∉ B.basin) : B.WayOut where
  vertex := γ
  vertex_zero_mem := h0
  isometric := hiso
  existsUnique_height n := by
    refine ⟨γ n, ⟨⟨n, rfl⟩, B.height_of_isometric_ray hiso h0 h1 n⟩, ?_⟩
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    rw [B.height_of_isometric_ray hiso h0 h1 m] at hm; rw [hm]

@[simp, grind =] theorem ofRay_vertex (B : ImpactedBuilding G) (γ : ℕ → V)
    (hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j) (h0 : γ 0 ∈ B.basin)
    (h1 : γ 1 ∉ B.basin) : (ofRay B γ hiso h0 h1).vertex = γ := by rfl

theorem vertex_injective (W : B.WayOut) : Function.Injective W.vertex := fun i j hij ↦ by
  have hd : G.dist (W.vertex i) (W.vertex j) = 0 := by simp [hij]
  rw [W.isometric] at hd; exact Nat.eq_of_dist_eq_zero hd

theorem vertex_one_notMem_basin (W : B.WayOut) : W.vertex 1 ∉ B.basin := fun h1 ↦ by
  have h0_spec : W.vertex 0 ∈ Set.range W.vertex ∧ B.height (W.vertex 0) = 0 :=
    ⟨⟨0, rfl⟩, B.height_eq_zero_iff.mpr W.vertex_zero_mem⟩
  have h1_spec : W.vertex 1 ∈ Set.range W.vertex ∧ B.height (W.vertex 1) = 0 :=
    ⟨⟨1, rfl⟩, B.height_eq_zero_iff.mpr h1⟩
  exact absurd (W.vertex_injective ((W.existsUnique_height 0).unique h1_spec h0_spec)) (by decide)

@[simp, grind =] theorem basinProj_vertex (W : B.WayOut) (n : ℕ) :
    B.basinProj (W.vertex n) = W.vertex 0 :=
  B.basinProj_of_isometric_ray W.isometric W.vertex_zero_mem W.vertex_one_notMem_basin n
@[simp, grind =] theorem height_vertex (W : B.WayOut) (n : ℕ) : B.height (W.vertex n) = n :=
  B.height_of_isometric_ray W.isometric W.vertex_zero_mem W.vertex_one_notMem_basin n
theorem mem_layer_vertex (W : B.WayOut) (n : ℕ) : W.vertex n ∈ B.layer n := by simp
theorem mem_basinAt_vertex (W : B.WayOut) (n : ℕ) : W.vertex n ∈ B.basinAt n := by simp
theorem notMem_basinAt_vertex_succ (W : B.WayOut) (n : ℕ) :
    W.vertex (n + 1) ∉ B.basinAt n := by simp
theorem adj_vertex_succ (W : B.WayOut) (n : ℕ) : G.Adj (W.vertex n) (W.vertex (n + 1)) := by
  rw [← dist_eq_one_iff_adj, W.isometric, Nat.dist_eq_sub_of_le (Nat.le_succ n)]; omega

/-- Every geodesic from `W.vertex (n + 1)` to `x ∈ B.basinAt n` enters `B.basinAt n` via
`W.vertex n`, so its length exceeds `G.dist (W.vertex n) x` by `1`. -/
theorem dist_vertex_succ_eq_add_one (W : B.WayOut) {n : ℕ} {x : V} (hx : x ∈ B.basinAt n) :
    G.dist (W.vertex (n + 1)) x = G.dist (W.vertex n) x + 1 := by
  have hd1 : G.dist (W.vertex (n + 1)) (W.vertex n) = 1 := by
    rw [W.isometric, Nat.dist_eq_sub_of_le_right (Nat.le_succ n)]; omega
  have hmin : ∀ w ∈ B.basinAt n, G.dist (W.vertex (n + 1)) (W.vertex n) ≤
      G.dist (W.vertex (n + 1)) w := fun w hw ↦ by
    rw [hd1]; exact B.connected.pos_dist_of_ne fun h ↦ W.notMem_basinAt_vertex_succ n (h ▸ hw)
  have hgate := gate_of_connected_induce B.isTree (B.induce_basinAt_connected n)
    (W.mem_basinAt_vertex n) hmin hx
  omega

private def walkFromRay {γ : ℕ → V} (hadj : ∀ n : ℕ, G.Adj (γ n) (γ (n + 1))) (a : ℕ) :
    (k : ℕ) → G.Walk (γ a) (γ (a + k))
  | 0 => Walk.nil
  | k + 1 => Walk.cons (hadj a) ((walkFromRay hadj (a + 1) k).copy rfl (congrArg γ (by omega)))

private lemma walkFromRay_length {γ : ℕ → V} (hadj : ∀ n : ℕ, G.Adj (γ n) (γ (n + 1)))
    (a k : ℕ) : (walkFromRay hadj a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [walkFromRay, ih (a + 1)]

private lemma isPath_walkFromRay (hG : G.IsAcyclic) {γ : ℕ → V}
    (hadj : ∀ n : ℕ, G.Adj (γ n) (γ (n + 1))) (hne : ∀ n : ℕ, γ (n + 2) ≠ γ n) (a k : ℕ) :
    (walkFromRay hadj a k).IsPath := by
  induction k generalizing a with
  | zero => exact Walk.IsPath.nil
  | succ k ih =>
    refine Walk.IsPath.cons ?_ ?_
    · rw [Walk.isPath_copy]; exact ih (a + 1)
    · cases k with
      | zero =>
        intro hmem
        rw [Walk.support_copy] at hmem
        simp only [walkFromRay, Walk.support_nil, List.mem_singleton] at hmem
        exact (hadj a).ne hmem
      | succ m =>
        intro hmem
        rw [Walk.support_copy] at hmem
        have hsnd := hG.eq_snd_of_adj_start (ih (a + 1)) (hadj a).symm hmem
        simp only [walkFromRay, Walk.snd_cons] at hsnd
        exact hne a hsnd.symm

/-- Any boundary vertex `o ∈ B.basin` with a neighbor `v₁ ∉ B.basin` admits a way out starting
with `W.vertex 0 = o` and `W.vertex 1 = v₁`, constructed inductively using `B.exists_two_adj`. -/
theorem exists_of_adj_notMem (B : ImpactedBuilding G) {o v₁ : V} (ho : o ∈ B.basin)
    (hadj : G.Adj o v₁) (hv₁ : v₁ ∉ B.basin) :
    ∃ W : B.WayOut, W.vertex 0 = o ∧ W.vertex 1 = v₁ := by
  classical
  have hstep_ex : ∀ prev curr : V, ∃ next : V, G.Adj curr next ∧ next ≠ prev := by
    intro prev curr
    obtain ⟨u, w, hne, hcu, hcw⟩ := B.exists_two_adj curr
    by_cases hu : u = prev
    · exact ⟨w, hcw, fun hw ↦ hne (hu.trans hw.symm)⟩
    · exact ⟨u, hcu, hu⟩
  let step : V → V → V := fun prev curr ↦ (hstep_ex prev curr).choose
  let pair : ℕ → V × V := Nat.rec (o, v₁) fun _ p ↦ (p.2, step p.1 p.2)
  let γ : ℕ → V := fun n ↦ (pair n).1
  have hadj_step : ∀ n : ℕ, G.Adj (γ n) (γ (n + 1))
    | 0 => hadj
    | n + 1 => (hstep_ex (pair n).1 (pair n).2).choose_spec.1
  have hne_step : ∀ n : ℕ, γ (n + 2) ≠ γ n := fun n ↦
    (hstep_ex (pair n).1 (pair n).2).choose_spec.2
  have hiso : ∀ i j : ℕ, G.dist (γ i) (γ j) = Nat.dist i j := by
    have hdist_add : ∀ a k : ℕ, G.dist (γ a) (γ (a + k)) = k := fun a k ↦ by
      rw [← isTree_length_eq_dist B.isTree
        (isPath_walkFromRay B.isAcyclic hadj_step hne_step a k), walkFromRay_length]
    intro i j
    rcases le_total i j with hij | hji
    · have h := hdist_add i (j - i)
      rw [Nat.add_sub_of_le hij] at h
      rw [h, Nat.dist_eq_sub_of_le hij]
    · have h := hdist_add j (i - j)
      rw [Nat.add_sub_of_le hji] at h
      rw [G.dist_comm, h, Nat.dist_eq_sub_of_le_right hji]
  exact ⟨ofRay B γ hiso ho hv₁, rfl, rfl⟩

end WayOut
end WayOut
end ImpactedBuilding

end Papers.arxiv_2601_08365
