module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.CoalesceMonotonicity
public import Papers.arxiv_2605_14882.PendantTrees
public import Papers.arxiv_2605_14882.CactusCycleShift
public import Papers.arxiv_2605_14882.ExtremalCactusModels
public import Papers.arxiv_2605_14882.SmallCacti

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic
import Papers.arxiv_2605_14882.GraphPowerCycles

/-!
# Structural Lemma and Extremal `k`-Cactus Theorem

Formalization of the extremal characterization and structural properties of maximizing `k`-cacti
and linear `k`-cacti from Section 4.2 of `arXiv:2605.14882v1` under standard Lean axioms:

- **Maximality predicates & canonical models on `Fin (m * k)`**: `exists_iso_fin_of_isKCactus`,
  `IsMaxKCactus`, `IsMaxLinearKCactus`, `exists_isMaxKCactus`, `exists_isMaxLinearKCactus`.
- **Lemma 4.4 (`\label{structurallma}`, lines 1440–1492)**: edge partition into cycles and
  pendant `k`-trees (`isMaxKCactus_edge_in_cycle_or_pendantKTree`,
  `isMaxLinearKCactus_edge_in_cycle_or_pendantKTree`), degree-`1` cycle-vertex property and
  shared-cycle vertex degree `2` (`isMaxKCactus_degree_eq_one_of_cycle_degree_eq_one`,
  `isMaxLinearKCactus_degree_eq_one_of_cycle_degree_eq_one`,
  `isMaxKCactus_common_cycle_vertex_degree_two`,
  `isMaxLinearKCactus_common_cycle_vertex_degree_two`), cycle lengths `2` and `3`
  (`isMaxKCactus_cycle_length_eq_two`, `isMaxLinearKCactus_cycle_length_eq_three`), and pendant
  leaf-bundle / cycle-hub lemmas (`isMaxKCactus_pendantEdge_in_cycle_traceVert`,
  `isMaxLinearKCactus_pendantEdge_in_cycle_traceVert`).
- **Theorem 4.5 (`\label{MainresutCactus111}`, lines 1513–1578)**: unique maximization of the
  largest matching root on `Ca_k(m, t)` (`3 ≤ k`, `4 ≤ m`, `0 ≤ t`) by `extCactus k m t`
  (`extCactus_zero_iso_kStar`, `isMaxKCactus_iso_extCactus`,
  `largestMatchingRoot_le_extCactus_of_four_le`,
  `largestMatchingRoot_eq_extCactus_iff_of_four_le`).

## Source correspondence

- `arXiv:2605.14882v1`, Section 4.2 (`\label{structurallma}` and `\label{MainresutCactus111}`,
  lines 1440–1578).
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

section SharedHelpers

private noncomputable def isoImageOfInjOn {V₁ V₂ : Type*} (G : Hypergraph V₁) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) : G.Iso (G.image f) := by
  let g : V(G) → V(G.image f) := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)),
      fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eqv := Equiv.ofBijective g hbij
  have hmap : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = f '' s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, eqv, Equiv.ofBijective_apply, g]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, hxy⟩⟩
  refine Iso.ofBijectiveEdges eqv
    (fun e he ↦ by rw [hmap e (G.subset_vertexSet_of_mem_edgeSet he)]; exact ⟨e, he, rfl⟩)
    fun e' ⟨e, he, h⟩ ↦ by
      have hsub := G.subset_vertexSet_of_mem_edgeSet he
      rw [← h, ← hmap e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact he

private lemma injOn_coalesceMap_disj {V : Type*} {G H : Hypergraph V} {u w : V}
    (hu : u ∈ V(G)) (hd : Disjoint V(G) V(H)) : Set.InjOn (coalesceMap u w) V(H) := by
  intro x hx y hy heq
  by_cases hxw : x = w <;> by_cases hyw : y = w
  · exact hxw.trans hyw.symm
  · rw [hxw, coalesceMap_self, coalesceMap_of_ne hyw] at heq
    exact (Set.disjoint_left.mp hd (heq ▸ hu) hy).elim
  · rw [hyw, coalesceMap_self, coalesceMap_of_ne hxw] at heq
    exact (Set.disjoint_left.mp hd (heq.symm ▸ hu) hx).elim
  · rwa [coalesceMap_of_ne hxw, coalesceMap_of_ne hyw] at heq

private lemma inter_image_coalesceMap_eq {V : Type*} {G H : Hypergraph V} {u w : V}
    (hu : u ∈ V(G)) (hw : w ∈ V(H)) (hd : Disjoint V(G) V(H)) :
    V(G) ∩ V(H.image (coalesceMap u w)) = {u} := by
  ext x; simp only [Set.mem_inter_iff, image_vertexSet, Set.mem_image, Set.mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨hu, w, hw, coalesceMap_self _ w⟩⟩
  rintro ⟨hxG, y, hyH, rfl⟩
  by_cases hyw : y = w
  · rw [hyw, coalesceMap_self]
  · rw [coalesceMap_of_ne hyw] at hxG; exact (Set.disjoint_left.mp hd hxG hyH).elim

private lemma isKCactus_of_isKTree {V : Type*} {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) :
    IsKCactus k T :=
  (IsHypertree.isLinearKCactus h.isKGraph.finite_vertexSet h.isKGraph.isUniform h.isHypertree).1

private lemma isLinearKCactus_of_isKTree {V : Type*} {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) :
    IsLinearKCactus k T :=
  IsHypertree.isLinearKCactus h.isKGraph.finite_vertexSet h.isKGraph.isUniform h.isHypertree

private lemma isKGraph_of_isKCactus {V : Type*} {k : ℕ} {H : Hypergraph V} (h : IsKCactus k H) :
    IsKGraph k H := isKGraph_iff.mpr ⟨h.finite_vertexSet, h.isUniform⟩

private lemma finite_hypergraph_fin (N : ℕ) : Finite (Hypergraph (Fin N)) := by
  refine Finite.of_injective (fun H : Hypergraph (Fin N) ↦ (V(H), E(H))) ?_
  intro G H h
  exact Hypergraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private lemma two_cycle_traceVerts_subset_edge {V : Type*} {H : Hypergraph V} {C : BergeCycle H}
    (hlen : C.length = 2) {e : Set V} (he : e ∈ C.edgeSet) : C.traceVerts ⊆ e := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
  cases w with
  | nil _ => simp at hw
  | @cons _ _ _ e₀ _ hx₀ hy₀ _ p => cases p with
    | nil _ => simp at hw
    | @cons _ _ _ e₁ _ hy₁ hz₀ _ q => cases q with
      | cons _ _ _ _ _ _ => simp [BergeCycle.length_ofWalk] at hlen
      | nil _ =>
        rw [BergeCycle.edgeSet_ofWalk] at he; rw [BergeCycle.traceVerts_ofWalk]
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, Set.mem_ofPred_eq] at he
        intro z hz
        simp only [Walk.vertices_cons, Walk.vertices_nil, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hz
        rcases he with rfl | rfl | h <;> rcases hz with rfl | rfl | rfl <;> first
          | exact hx₀ | exact hy₀ | exact hz₀ | exact hy₁ | exact absurd h (by simp)

private lemma not_isPendantEdge_of_mem_two_cycle {V : Type*} {k : ℕ} {H : Hypergraph V}
    (hK : IsKCactus k H) {C : BergeCycle H} (hlen : C.length = 2) {e : Set V}
    (heC : e ∈ C.edgeSet) : ¬ IsPendantEdge k H e := fun hpe ↦ by
  have hsub_tr := two_cycle_traceVerts_subset_edge hlen heC
  have hsub_one : {v ∈ e | H.degree v = 1} ⊆ e \ C.traceVerts := fun v ⟨hve, hdv⟩ ↦
    ⟨hve, fun htr ↦ by
      rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
      rw [BergeCycle.traceVerts_ofWalk] at htr
      have := two_le_degree_of_mem_isCycle_vertices hK.finite_vertexSet hw htr; omega⟩
  have hef := hK.isUniform.finite_of_mem (C.edgeSet_subset heC)
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub_tr hef
  rw [BergeCycle.ncard_traceVerts, hlen, hK.isUniform.ncard_eq (C.edgeSet_subset heC)] at hadd
  have hle := Set.ncard_le_ncard hsub_one hef.sdiff
  have hp := (isPendantEdge_iff.mp hpe).2; omega

private lemma cycle_union_ncard_eq {V : Type*} {k t len : ℕ} {H : Hypergraph V}
    (hK : IsKCactus k H) (hcyc : cycleCount H = t)
    (hlen : ∀ C : BergeCycle H, C.length = len) :
    (⋃ C : BergeCycle H, C.edgeSet).ncard = len * t := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  let _ : Finite (BergeCycle H) := BergeCycle.finite hK.finite_vertexSet
  let _ : Fintype (BergeCycle H) := Fintype.ofFinite _
  let ECyc : Set (Set V) := ⋃ C : BergeCycle H, C.edgeSet
  let ef : BergeCycle H → Finset (Set V) := fun C ↦ C.finite_edgeSet.toFinset
  have hfin_ECyc : ECyc.Finite := hEfin.subset (Set.iUnion_subset fun C ↦ C.edgeSet_subset)
  have hdisj : ((Finset.univ : Finset (BergeCycle H)) : Set (BergeCycle H)).PairwiseDisjoint ef :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      Set.disjoint_left.mp (hK.disjoint_edgeSet_of_ne hne)
        ((Set.Finite.mem_toFinset _).mp h₁) ((Set.Finite.mem_toFinset _).mp h₂)
  have hbij : hfin_ECyc.toFinset = Finset.univ.biUnion ef := Finset.ext fun e ↦ by
    simp [ECyc, ef, Set.Finite.mem_toFinset]
  rw [Set.ncard_eq_toFinset_card ECyc hfin_ECyc, hbij, Finset.card_biUnion hdisj]
  have hconst : ∀ C : BergeCycle H, (ef C).card = len := fun C ↦ by
    rw [← Set.ncard_eq_toFinset_card _ C.finite_edgeSet, ← BergeCycle.length_def, hlen C]
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← cycleCount_def, hcyc, mul_comm]

private lemma split_walk_at_edge {V : Type*} {G : Hypergraph V} :
    ∀ {a b : V} (w : G.Walk a b) {e : Set V}, e ∈ w.edges →
      ∃ (x y : V) (he : e ∈ E(G)) (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y)
        (q₁ : G.Walk a x) (q₂ : G.Walk y b),
        w = q₁.append (.cons e he hx hy hxy q₂) ∧ e ∉ q₁.edges
  | _, _, .nil _, _, he => by simp at he
  | a, _, @Walk.cons _ _ _ c _ f hf ha hc hac r, e, he => by
    by_cases hfe : f = e
    · subst hfe
      exact ⟨a, c, hf, ha, hc, hac, .nil (G.mem_vertexSet_of_mem_edgeSet hf ha), r, rfl, by simp⟩
    · obtain ⟨x, y, heG, hx, hy, hxy, q₁, q₂, hr_eq, hnot⟩ :=
        split_walk_at_edge r ((List.mem_cons.mp he).resolve_left fun h ↦ hfe h.symm)
      exact ⟨x, y, heG, hx, hy, hxy, .cons f hf ha hc hac q₁, q₂, hr_eq ▸ rfl,
        by simp [Ne.symm hfe, hnot]⟩

private lemma walk_exists_last_edge {V : Type*} {H : Hypergraph V} :
    ∀ {a b : V} (q : H.Walk a b), 1 ≤ q.length → ∃ f ∈ q.edges, b ∈ f
  | _, _, .nil _, h => by simp at h
  | _, _, .cons e _ _ hb _ (.nil _), _ => ⟨e, by simp, hb⟩
  | _, _, .cons _ _ _ _ _ (.cons f hf ha hb hab r), _ =>
    let ⟨g, hg, hbg⟩ := walk_exists_last_edge (.cons f hf ha hb hab r) (by simp)
    ⟨g, List.mem_cons_of_mem _ hg, hbg⟩

private def liftWalkEdges {V : Type*} {G₁ G₂ : Hypergraph V} :
    ∀ {a b : V} (w : G₁.Walk a b), b ∈ V(G₂) → (∀ e ∈ w.edges, e ∈ E(G₂)) → G₂.Walk a b
  | _, _, .nil _, hb, _ => .nil hb
  | _, _, .cons e _ ha hc hac p, hb, hE =>
    .cons e (hE e (.head _)) ha hc hac (liftWalkEdges p hb fun f hf ↦ hE f (.tail _ hf))

private lemma liftWalkEdges_vertices {V : Type*} {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges w hb hE).vertices = w.vertices := by induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_edges {V : Type*} {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges w hb hE).edges = w.edges := by induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_isCycle {V : Type*} {G₁ G₂ : Hypergraph V} {a : V} (w : G₁.Walk a a)
    (ha : a ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) (hw : w.IsCycle) :
    (liftWalkEdges w ha hE).IsCycle := by
  rw [Walk.isCycle_iff, ← Walk.length_edges, liftWalkEdges_edges, liftWalkEdges_vertices,
    Walk.length_edges, ← Walk.isCycle_iff]; exact hw

private lemma unique_cycle_of_cycleCount_eq_one {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (hcyc : cycleCount H = 1) : ∃ C₀ : BergeCycle H, ∀ C : BergeCycle H, C = C₀ := by
  obtain ⟨C₀⟩ := (cycleCount_pos_iff_nonempty hV).mp (by omega)
  let _ : Finite (BergeCycle H) := BergeCycle.finite hV
  have hsub : Subsingleton (BergeCycle H) :=
    (Nat.card_eq_one_iff_unique.mp (cycleCount_def H ▸ hcyc)).1
  exact ⟨C₀, fun C ↦ Subsingleton.elim C C₀⟩

end SharedHelpers

/-! ### Section 1: Maximality Predicates and Existence on `Fin (m * k)` -/

section MaximalityAndExistence

variable {V W V₁ V₂ : Type*}

/-- Any `k`-cactus (`1 ≤ k`) of nonempty size `m` (`1 ≤ m`) is isomorphic to a hypergraph on
`Fin (m * k)`. -/
theorem exists_iso_fin_of_isKCactus {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = m) :
    ∃ H' : Hypergraph (Fin (m * k)), Nonempty (H.Iso H') := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  have hEne : E(H).Nonempty := (Set.ncard_pos hEfin).mp (by rw [← size_def, hsz]; omega)
  let E₀ : Finset (Set V) := hEfin.toFinset
  let V₀ : Finset V := hK.finite_vertexSet.toFinset
  let edgeF : Set V → Finset V := fun e ↦ V₀.filter (· ∈ e)
  have hsubV : V₀ ⊆ E₀.biUnion edgeF := fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := exists_mem_edgeSet_of_mem_vertexSet hK.isConnected
      (hK.isUniform.hasNonemptyEdges hk) hEne (hK.finite_vertexSet.mem_toFinset.mp hx)
    exact Finset.mem_biUnion.mpr ⟨e, hEfin.mem_toFinset.mpr he, Finset.mem_filter.mpr ⟨hx, hxe⟩⟩
  have hle : H.order ≤ m * k := by
    calc H.order = V₀.card := by rw [order_def, Set.ncard_eq_toFinset_card _ hK.finite_vertexSet]
      _ ≤ (E₀.biUnion edgeF).card := Finset.card_le_card hsubV
      _ ≤ ∑ e ∈ E₀, (edgeF e).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ E₀, k := Finset.sum_congr rfl fun e he ↦ by
          have heE : e ∈ E(H) := hEfin.mem_toFinset.mp he
          have hefin := hK.isUniform.finite_of_mem heE
          have heq : edgeF e = hefin.toFinset := Finset.ext fun x ↦ by
            simp only [edgeF, Finset.mem_filter, Set.Finite.mem_toFinset, V₀]
            exact ⟨And.right, fun h ↦ ⟨H.mem_vertexSet_of_mem_edgeSet heE h, h⟩⟩
          rw [heq, ← Set.ncard_eq_toFinset_card _ hefin, hK.isUniform.ncard_eq heE]
      _ = m * k := by
          rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hEfin, ← size_def, hsz]
  obtain ⟨eV⟩ := equivFin_of_ncard hK.finite_vertexSet (order_def H).symm
  let g : V → Fin (m * k) := fun x ↦
    if hx : x ∈ V(H) then Fin.castLE hle (eV ⟨x, hx⟩) else ⟨0, Nat.mul_pos hm hk⟩
  have hinj : Set.InjOn g V(H) := fun x hx y hy hxy ↦ by
    dsimp only [g] at hxy; split_ifs at hxy
    exact congrArg Subtype.val (eV.injective (Fin.castLE_inj.mp hxy))
  exact ⟨H.image g, ⟨isoImageOfInjOn H g hinj⟩⟩

/-- A hypergraph `H` is *maximizing in `Ca_k(m, t)`* if it is a `k`-cactus of size `m` and cycle
count `t` whose largest matching root dominates every `k`-cactus on `Fin (m * k)` of size `m` and
cycle count `t`. -/
def IsMaxKCactus (k m t : ℕ) (H : Hypergraph V) : Prop :=
  IsKCactus k H ∧ H.size = m ∧ cycleCount H = t ∧
    ∀ G : Hypergraph (Fin (m * k)), IsKCactus k G → G.size = m → cycleCount G = t →
      largestMatchingRoot k G ≤ largestMatchingRoot k H

lemma isMaxKCactus_def (k m t : ℕ) (H : Hypergraph V) :
    IsMaxKCactus k m t H ↔ IsKCactus k H ∧ H.size = m ∧ cycleCount H = t ∧
      ∀ G : Hypergraph (Fin (m * k)), IsKCactus k G → G.size = m → cycleCount G = t →
        largestMatchingRoot k G ≤ largestMatchingRoot k H := Iff.rfl

@[simp, grind =] theorem isMaxKCactus_iff {k m t : ℕ} {H : Hypergraph V} :
    IsMaxKCactus k m t H ↔ IsKCactus k H ∧ H.size = m ∧ cycleCount H = t ∧
      ∀ G : Hypergraph (Fin (m * k)), IsKCactus k G → G.size = m → cycleCount G = t →
        largestMatchingRoot k G ≤ largestMatchingRoot k H := Iff.rfl

/-- A hypergraph `H` is *maximizing in `LCa_k(m, t)`* if it is a linear `k`-cactus of size `m` and
cycle count `t` whose largest matching root dominates every linear `k`-cactus on `Fin (m * k)` of
size `m` and cycle count `t`. -/
def IsMaxLinearKCactus (k m t : ℕ) (H : Hypergraph V) : Prop :=
  IsLinearKCactus k H ∧ H.size = m ∧ cycleCount H = t ∧
    ∀ G : Hypergraph (Fin (m * k)), IsLinearKCactus k G → G.size = m → cycleCount G = t →
      largestMatchingRoot k G ≤ largestMatchingRoot k H

lemma isMaxLinearKCactus_def (k m t : ℕ) (H : Hypergraph V) :
    IsMaxLinearKCactus k m t H ↔ IsLinearKCactus k H ∧ H.size = m ∧ cycleCount H = t ∧
      ∀ G : Hypergraph (Fin (m * k)), IsLinearKCactus k G → G.size = m → cycleCount G = t →
        largestMatchingRoot k G ≤ largestMatchingRoot k H := Iff.rfl

@[simp, grind =] theorem isMaxLinearKCactus_iff {k m t : ℕ} {H : Hypergraph V} :
    IsMaxLinearKCactus k m t H ↔ IsLinearKCactus k H ∧ H.size = m ∧ cycleCount H = t ∧
      ∀ G : Hypergraph (Fin (m * k)), IsLinearKCactus k G → G.size = m → cycleCount G = t →
        largestMatchingRoot k G ≤ largestMatchingRoot k H := Iff.rfl

/-- Any `k`-cactus in an arbitrary universe has largest matching root at most that of any
maximizing `k`-cactus in `Ca_k(m, t)` (`1 ≤ k`, `1 ≤ m`). -/
theorem IsMaxKCactus.le_of_isKCactus {k m t : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {H : Hypergraph V}
    (hmax : IsMaxKCactus k m t H) {G : Hypergraph W} (hK : IsKCactus k G) (hsz : G.size = m)
    (hcyc : cycleCount G = t) :
    largestMatchingRoot k G ≤ largestMatchingRoot k H := by
  obtain ⟨G', ⟨φ⟩⟩ := exists_iso_fin_of_isKCactus hk hm hK hsz
  rw [Iso.largestMatchingRoot_eq φ]
  exact hmax.2.2.2 G' ((Iso.isKCactus_iff φ).mp hK) (φ.size_eq.symm.trans hsz)
    ((Iso.cycleCount_eq φ).symm.trans hcyc)

/-- Any linear `k`-cactus in an arbitrary universe has largest matching root at most that of any
maximizing linear `k`-cactus in `LCa_k(m, t)` (`1 ≤ k`, `1 ≤ m`). -/
theorem IsMaxLinearKCactus.le_of_isLinearKCactus {k m t : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxLinearKCactus k m t H) {G : Hypergraph W}
    (hL : IsLinearKCactus k G) (hsz : G.size = m) (hcyc : cycleCount G = t) :
    largestMatchingRoot k G ≤ largestMatchingRoot k H := by
  obtain ⟨G', ⟨φ⟩⟩ := exists_iso_fin_of_isKCactus hk hm hL.isKCactus hsz
  rw [Iso.largestMatchingRoot_eq φ]
  exact hmax.2.2.2 G' ((Iso.isLinearKCactus_iff φ).mp hL) (φ.size_eq.symm.trans hsz)
    ((Iso.cycleCount_eq φ).symm.trans hcyc)

/-- Whenever `Ca_k(m, t)` (`1 ≤ k`, `1 ≤ m`) is nonempty, there exists a maximizing `k`-cactus on
`Fin (m * k)`. -/
theorem exists_isMaxKCactus {k m t : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hne : ∃ G : Hypergraph W, IsKCactus k G ∧ G.size = m ∧ cycleCount G = t) :
    ∃ H : Hypergraph (Fin (m * k)), IsMaxKCactus k m t H := by
  classical
  have : Finite (Hypergraph (Fin (m * k))) := finite_hypergraph_fin (m * k)
  let S : Set (Hypergraph (Fin (m * k))) := {G | IsKCactus k G ∧ G.size = m ∧ cycleCount G = t}
  let hs : Finset (Hypergraph (Fin (m * k))) := (Set.toFinite S).toFinset
  obtain ⟨G, hG, hGsz, hGcyc⟩ := hne
  obtain ⟨G', ⟨φ⟩⟩ := exists_iso_fin_of_isKCactus hk hm hG hGsz
  have hG'_mem : G' ∈ hs := (Set.Finite.mem_toFinset _).mpr ⟨(Iso.isKCactus_iff φ).mp hG,
    φ.size_eq.symm.trans hGsz, (Iso.cycleCount_eq φ).symm.trans hGcyc⟩
  obtain ⟨H, hH_mem, hH_max⟩ := hs.exists_max_image (fun G ↦ largestMatchingRoot k G) ⟨G', hG'_mem⟩
  obtain ⟨hHK, hHsz, hHcyc⟩ := (Set.Finite.mem_toFinset _).mp hH_mem
  exact ⟨H, hHK, hHsz, hHcyc, fun G₀ h₀K h₀sz h₀cyc ↦
    hH_max G₀ ((Set.Finite.mem_toFinset _).mpr ⟨h₀K, h₀sz, h₀cyc⟩)⟩

/-- Whenever `LCa_k(m, t)` (`1 ≤ k`, `1 ≤ m`) is nonempty, there exists a maximizing linear
`k`-cactus on `Fin (m * k)`. -/
theorem exists_isMaxLinearKCactus {k m t : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hne : ∃ G : Hypergraph W, IsLinearKCactus k G ∧ G.size = m ∧ cycleCount G = t) :
    ∃ H : Hypergraph (Fin (m * k)), IsMaxLinearKCactus k m t H := by
  classical
  have : Finite (Hypergraph (Fin (m * k))) := finite_hypergraph_fin (m * k)
  let S : Set (Hypergraph (Fin (m * k))) :=
    {G | IsLinearKCactus k G ∧ G.size = m ∧ cycleCount G = t}
  let hs : Finset (Hypergraph (Fin (m * k))) := (Set.toFinite S).toFinset
  obtain ⟨G, hG, hGsz, hGcyc⟩ := hne
  obtain ⟨G', ⟨φ⟩⟩ := exists_iso_fin_of_isKCactus hk hm hG.isKCactus hGsz
  have hG'_mem : G' ∈ hs := (Set.Finite.mem_toFinset _).mpr
    ⟨(Iso.isLinearKCactus_iff φ).mp hG, φ.size_eq.symm.trans hGsz,
      (Iso.cycleCount_eq φ).symm.trans hGcyc⟩
  obtain ⟨H, hH_mem, hH_max⟩ := hs.exists_max_image (fun G ↦ largestMatchingRoot k G) ⟨G', hG'_mem⟩
  obtain ⟨hHL, hHsz, hHcyc⟩ := (Set.Finite.mem_toFinset _).mp hH_mem
  exact ⟨H, hHL, hHsz, hHcyc, fun G₀ h₀L h₀sz h₀cyc ↦
    hH_max G₀ ((Set.Finite.mem_toFinset _).mpr ⟨h₀L, h₀sz, h₀cyc⟩)⟩

/-- Hypergraph isomorphism preserves maximality in `Ca_k(m, t)`. -/
theorem IsMaxKCactus.of_iso {k m t : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (hmax : IsMaxKCactus k m t G) (φ : G.Iso H) : IsMaxKCactus k m t H :=
  ⟨(Iso.isKCactus_iff φ).mp hmax.1, φ.size_eq.symm.trans hmax.2.1,
    (Iso.cycleCount_eq φ).symm.trans hmax.2.2.1,
    fun G' hK hsz hcyc ↦ (hmax.2.2.2 G' hK hsz hcyc).trans_eq (Iso.largestMatchingRoot_eq φ)⟩

/-- Hypergraph isomorphism preserves maximality in `LCa_k(m, t)`. -/
theorem IsMaxLinearKCactus.of_iso {k m t : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (hmax : IsMaxLinearKCactus k m t G) (φ : G.Iso H) : IsMaxLinearKCactus k m t H :=
  ⟨(Iso.isLinearKCactus_iff φ).mp hmax.1, φ.size_eq.symm.trans hmax.2.1,
    (Iso.cycleCount_eq φ).symm.trans hmax.2.2.1,
    fun G' hL hsz hcyc ↦ (hmax.2.2.2 G' hL hsz hcyc).trans_eq (Iso.largestMatchingRoot_eq φ)⟩

end MaximalityAndExistence

/-! ### Section 2: Structural Properties of Maximizing `k`-Cacti and Linear `k`-Cacti -/

section StructuralLemma

variable {V : Type*}

private lemma edge_in_cycle_or_pendant_aux {k m t : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t)
    (hopt : ∀ {s : ℕ} (G : Hypergraph (V ⊕ Fin s)),
      IsKCactus k G → (H.IsLinear → G.IsLinear) → G.size = m → cycleCount G = t →
        largestMatchingRoot k G ≤ largestMatchingRoot k H)
    {e : Set V} (he : e ∈ E(H)) : EdgeInCycle H e ∨ EdgeInPendantKTree k H e := by
  by_contra hnot; push Not at hnot
  obtain ⟨s, hs, T, w, F, v, hT, hw_inj, hw_mem, hF_prop, hdFF, ⟨φH⟩, hres⟩ :=
    exists_coalesceMulti_of_not_cycle_not_pendant hk hK he hnot.1 hnot.2
  obtain ⟨i₀, hlt⟩ := largestMatchingRoot_coalesceMulti_lt hk hs hT hw_inj hw_mem
    (fun i ↦ ⟨isKGraph_of_isKCactus (hF_prop i).1, (hF_prop i).1.isConnected,
      (hF_prop i).2.1, (hF_prop i).2.2.2.1⟩)
    (fun i ↦ (hF_prop i).2.2.2.2) hdFF
  obtain ⟨hC', hsz', hcc', hlin'⟩ := hres i₀
  have hle := hopt (coalesceMulti T (fun _ ↦ w i₀) F v) hC' hlin' (hsz'.trans hsz)
    (hcc'.trans hcyc)
  rw [← Iso.largestMatchingRoot_eq φH] at hlt
  exact hlt.not_ge hle

/-- Every hyperedge of a maximizing `k`-cactus (`2 ≤ k`, `1 ≤ m`) lies in either a Berge cycle
or a pendant `k`-tree. -/
theorem isMaxKCactus_edge_in_cycle_or_pendantKTree {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxKCactus k m t H) {e : Set V} (he : e ∈ E(H)) :
    EdgeInCycle H e ∨ EdgeInPendantKTree k H e :=
  edge_in_cycle_or_pendant_aux hk hmax.1 hmax.2.1 hmax.2.2.1
    (fun _ hC _ hsz hcyc ↦ hmax.le_of_isKCactus (by omega) hm hC hsz hcyc) he

/-- Every hyperedge of a maximizing linear `k`-cactus (`2 ≤ k`, `1 ≤ m`) lies in either a Berge
cycle or a pendant `k`-tree. -/
theorem isMaxLinearKCactus_edge_in_cycle_or_pendantKTree {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxLinearKCactus k m t H) {e : Set V} (he : e ∈ E(H)) :
    EdgeInCycle H e ∨ EdgeInPendantKTree k H e :=
  edge_in_cycle_or_pendant_aux hk hmax.1.isKCactus hmax.2.1 hmax.2.2.1
    (fun _ hC hlin hsz hcyc ↦
      hmax.le_of_isLinearKCactus (by omega) hm ⟨hC, hlin hmax.1.isLinear⟩ hsz hcyc) he

private lemma degree_eq_one_of_cycle_deg_one_aux {k m t : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t)
    (hopt : ∀ (G : Hypergraph (V ⊕ Unit)),
      IsKCactus k G → (H.IsLinear → G.IsLinear) → G.size = m → cycleCount G = t →
        largestMatchingRoot k G ≤ largestMatchingRoot k H)
    {C : BergeCycle H} {v : V} (hv : v ∈ C.vertexSet) (hdegC : C.toHypergraph.degree v = 1) :
    H.degree v = 1 := by
  have hpos : 0 < H.degree v := by
    obtain ⟨e, heC, hve⟩ := BergeCycle.mem_vertexSet_iff.mp hv
    exact (Set.ncard_pos (H.finite_incEdges hK.finite_vertexSet v)).mpr
      ⟨e, C.edgeSet_subset heC, hve⟩
  by_contra hne
  obtain ⟨H₁, H₂, u_v, u_v', root₂, hd12, hH₁, hH₂, hH₂_ne, hu_v, hu_v', hroot₂, _, hadj, hdu',
    hdv, ⟨φH⟩, hC', hsz', hcc', hlin'⟩ :=
    exists_coalesce_of_cycle_deg_one hk hK hv hdegC (by omega)
  have hlt := largestMatchingRoot_coalesce_lt_of_deg_one hk
    (isKGraph_of_isKCactus hH₁) (isKGraph_of_isKCactus hH₂) hH₁.isConnected hH₂.isConnected
    hd12 hu_v' hu_v hroot₂ hH₂_ne hadj hdu' hdv
  have hle := hopt (coalesce H₁ u_v' H₂ root₂) hC' hlin' (hsz'.trans hsz) (hcc'.trans hcyc)
  rw [← Iso.largestMatchingRoot_eq φH] at hlt
  exact hlt.not_ge hle

/-- In a maximizing `k`-cactus (`2 ≤ k`, `1 ≤ m`), any cycle vertex of cycle-degree `1` has total
degree `1` in `H`. -/
theorem isMaxKCactus_degree_eq_one_of_cycle_degree_eq_one {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxKCactus k m t H) {C : BergeCycle H} {v : V}
    (hv : v ∈ C.vertexSet) (hdegC : C.toHypergraph.degree v = 1) : H.degree v = 1 :=
  degree_eq_one_of_cycle_deg_one_aux hk hmax.1 hmax.2.1 hmax.2.2.1
    (fun _ hC _ hsz hcyc ↦ hmax.le_of_isKCactus (by omega) hm hC hsz hcyc) hv hdegC

/-- In a maximizing linear `k`-cactus (`2 ≤ k`, `1 ≤ m`), any cycle vertex of cycle-degree `1` has
total degree `1` in `H`. -/
theorem isMaxLinearKCactus_degree_eq_one_of_cycle_degree_eq_one {k m t : ℕ} (hk : 2 ≤ k)
    (hm : 1 ≤ m) {H : Hypergraph V} (hmax : IsMaxLinearKCactus k m t H) {C : BergeCycle H}
    {v : V} (hv : v ∈ C.vertexSet) (hdegC : C.toHypergraph.degree v = 1) : H.degree v = 1 :=
  degree_eq_one_of_cycle_deg_one_aux hk hmax.1.isKCactus hmax.2.1 hmax.2.2.1
    (fun _ hC hlin hsz hcyc ↦
      hmax.le_of_isLinearKCactus (by omega) hm ⟨hC, hlin hmax.1.isLinear⟩ hsz hcyc) hv hdegC

private lemma common_cycle_vertex_degree_two_aux {k : ℕ} {H : Hypergraph V} (hK : IsKCactus k H)
    (hdeg1 : ∀ (C : BergeCycle H) (v : V), v ∈ C.vertexSet →
      C.toHypergraph.degree v = 1 → H.degree v = 1)
    {C₁ C₂ : BergeCycle H} (hne : C₁ ≠ C₂) {u : V} (hu1 : u ∈ C₁.vertexSet)
    (hu2 : u ∈ C₂.vertexSet) :
    C₁.toHypergraph.degree u = 2 ∧ C₂.toHypergraph.degree u = 2 := by
  obtain ⟨e₁, he₁C, hue₁⟩ := BergeCycle.mem_vertexSet_iff.mp hu1
  obtain ⟨e₂, he₂C, hue₂⟩ := BergeCycle.mem_vertexSet_iff.mp hu2
  have he12 : e₁ ≠ e₂ := fun h ↦
    Set.disjoint_left.mp (hK.disjoint_edgeSet_of_ne hne) he₁C (h ▸ he₂C)
  have h2le : 2 ≤ H.degree u := by
    have hsub : ({e₁, e₂} : Set (Set V)) ⊆ H.incEdges u := by
      rintro e (rfl | rfl)
      · exact ⟨C₁.edgeSet_subset he₁C, hue₁⟩
      · exact ⟨C₂.edgeSet_subset he₂C, hue₂⟩
    have hle := Set.ncard_le_ncard hsub (H.finite_incEdges hK.finite_vertexSet u)
    rwa [Set.ncard_pair he12, ← degree_def] at hle
  have htr : ∀ (C : BergeCycle H), u ∈ C.vertexSet → C.toHypergraph.degree u = 2 := fun C huC ↦ by
    by_cases htr : u ∈ C.traceVerts
    · exact hK.degree_toHypergraph_eq_two htr
    · have := hdeg1 C u huC (hK.degree_toHypergraph_eq_one ⟨huC, htr⟩); omega
  exact ⟨htr C₁ hu1, htr C₂ hu2⟩

/-- In a maximizing `k`-cactus (`2 ≤ k`, `1 ≤ m`), any vertex shared by two distinct cycles `C₁`
and `C₂` has cycle-degree `2` in both `C₁` and `C₂`. -/
theorem isMaxKCactus_common_cycle_vertex_degree_two {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxKCactus k m t H) {C₁ C₂ : BergeCycle H} (hne : C₁ ≠ C₂)
    {u : V} (hu1 : u ∈ C₁.vertexSet) (hu2 : u ∈ C₂.vertexSet) :
    C₁.toHypergraph.degree u = 2 ∧ C₂.toHypergraph.degree u = 2 :=
  common_cycle_vertex_degree_two_aux hmax.1
    (fun _ _ hv h ↦ isMaxKCactus_degree_eq_one_of_cycle_degree_eq_one hk hm hmax hv h)
    hne hu1 hu2

/-- In a maximizing linear `k`-cactus (`2 ≤ k`, `1 ≤ m`), any vertex shared by two distinct cycles
`C₁` and `C₂` has cycle-degree `2` in both `C₁` and `C₂`. -/
theorem isMaxLinearKCactus_common_cycle_vertex_degree_two {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxLinearKCactus k m t H) {C₁ C₂ : BergeCycle H}
    (hne : C₁ ≠ C₂) {u : V} (hu1 : u ∈ C₁.vertexSet) (hu2 : u ∈ C₂.vertexSet) :
    C₁.toHypergraph.degree u = 2 ∧ C₂.toHypergraph.degree u = 2 :=
  common_cycle_vertex_degree_two_aux hmax.1.isKCactus
    (fun _ _ hv h ↦ isMaxLinearKCactus_degree_eq_one_of_cycle_degree_eq_one hk hm hmax hv h)
    hne hu1 hu2

/-- Every cycle of a maximizing `k`-cactus in `Ca_k(m, t)` (`3 ≤ k`, `4 ≤ m`) has length `2`. -/
theorem isMaxKCactus_cycle_length_eq_two {k m t : ℕ} (hk : 3 ≤ k) (hm : 4 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxKCactus k m t H) (C : BergeCycle H) : C.length = 2 := by
  classical
  have h2le : 2 ≤ C.length := C.two_le_length
  by_contra hne2
  have h3le : 3 ≤ C.length := by omega
  rcases Nat.eq_or_lt_of_le h3le with hlen3 | hlen4
  · have hK := hmax.1
    have hsz := hmax.2.1
    have hsum := hK.size_eq_length_add_sum_branchAt_size C
    rw [hsz, ← hlen3] at hsum
    have hVCfin := hK.finite_vertexSet.subset C.vertexSet_subset
    have hsum_pos : 0 < ∑ v ∈ hVCfin.toFinset, (branchAt H C v).size := by omega
    obtain ⟨v₀, hv₀_mem, hv₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    have hv₀C : v₀ ∈ C.vertexSet := hVCfin.mem_toFinset.mp hv₀_mem
    have hB_cact := hK.isKCactus_branchAt hv₀C
    have hB_ne : E(branchAt H C v₀).Nonempty :=
      (Set.ncard_pos ((branchAt H C v₀).finite_edgeSet_of_finite_vertexSet
        hB_cact.finite_vertexSet)).mp (by rw [← size_def]; exact Nat.pos_of_ne_zero hv₀_pos)
    obtain ⟨f₀, hf₀B, hv₀f₀⟩ := exists_mem_edgeSet_of_mem_vertexSet hB_cact.isConnected
      (hB_cact.isUniform.hasNonemptyEdges (by omega)) hB_ne (mem_branchAt_vertexSet_self hv₀C)
    have hf₀H : f₀ ∈ E(H) := (branchAt_isSubhypergraph H C v₀).2 hf₀B
    have hf₀C : f₀ ∉ C.edgeSet :=
      Set.disjoint_left.mp (disjoint_cycle_branchAt_edgeSet H C v₀).symm hf₀B
    have hv₀_tr : v₀ ∈ C.traceVerts := by_contra fun hnot ↦ by
      have hdeg1 : H.degree v₀ = 1 :=
        isMaxKCactus_degree_eq_one_of_cycle_degree_eq_one (by omega) (by omega) hmax hv₀C
          (hmax.1.degree_toHypergraph_eq_one ⟨hv₀C, hnot⟩)
      obtain ⟨e_c, he_c, hv₀e⟩ := BergeCycle.mem_vertexSet_iff.mp hv₀C
      have hne_ef : e_c ≠ f₀ := fun h ↦ hf₀C (h ▸ he_c)
      have hsub : ({e_c, f₀} : Set (Set V)) ⊆ H.incEdges v₀ := by
        rintro e (rfl | rfl)
        · exact ⟨C.edgeSet_subset he_c, hv₀e⟩
        · exact ⟨hf₀H, hv₀f₀⟩
      have hle := Set.ncard_le_ncard hsub (H.finite_incEdges hmax.1.finite_vertexSet v₀)
      rw [Set.ncard_pair hne_ef, ← degree_def, hdeg1] at hle; omega
    obtain ⟨v₁, e₀, hv₀_inc, hv₁_inc, h01⟩ := C.exists_inc_partner_of_mem_traceVerts hv₀_tr
    obtain ⟨hC', hsz', hcc', _⟩ := shiftHypergraph_cycle_ge_three_isKCactus (by omega) hmax.1
      h3le (Or.inl hk) hv₀_inc hv₁_inc h01
    have hlt := largestMatchingRoot_lt_shiftHypergraph_cycle_three hk hmax.1 hlen3.symm
      hv₀_inc hv₁_inc h01 ⟨hf₀H, hv₀f₀⟩ hf₀C
    have hle := hmax.le_of_isKCactus (by omega) (by omega) hC' (hsz'.trans hmax.2.1)
      (hcc'.trans hmax.2.2.1)
    exact hlt.not_ge hle
  · obtain ⟨v₀, v₁, e₀, hv₀, hv₁, h01⟩ := C.exists_inc_edge_pair
    obtain ⟨hC', hsz', hcc', _⟩ := shiftHypergraph_cycle_ge_three_isKCactus (by omega) hmax.1
      h3le (Or.inl hk) hv₀ hv₁ h01
    have hlt := largestMatchingRoot_lt_shiftHypergraph_cycle_ge_four (by omega) hmax.1 hlen4
      hv₀ hv₁ h01
    have hle := hmax.le_of_isKCactus (by omega) (by omega) hC' (hsz'.trans hmax.2.1)
      (hcc'.trans hmax.2.2.1)
    exact hlt.not_ge hle

/-- Every cycle of a maximizing linear `k`-cactus in `LCa_k(m, t)` (`2 ≤ k`, `1 ≤ m`) has length
`3`. -/
theorem isMaxLinearKCactus_cycle_length_eq_three {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxLinearKCactus k m t H) (C : BergeCycle H) : C.length = 3 := by
  have h3le : 3 ≤ C.length := by
    rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
    rw [BergeCycle.length_ofWalk]
    exact le_egirth.mp (three_le_egirth_iff_isLinear.mpr hmax.1.isLinear) u w hw
  by_contra hne3
  have h4le : 4 ≤ C.length := by omega
  obtain ⟨v₀, v₁, e₀, hv₀, hv₁, h01⟩ := C.exists_inc_edge_pair
  obtain ⟨hC', hsz', hcc', hlin'⟩ := shiftHypergraph_cycle_ge_three_isKCactus hk hmax.1.isKCactus
    h3le (Or.inr h4le) hv₀ hv₁ h01
  have hlt := largestMatchingRoot_lt_shiftHypergraph_cycle_ge_four hk hmax.1.isKCactus h4le
    hv₀ hv₁ h01
  have hle := hmax.le_of_isLinearKCactus (by omega) hm ⟨hC', hlin' h4le hmax.1.isLinear⟩
    (hsz'.trans hmax.2.1) (hcc'.trans hmax.2.2.1)
  exact hlt.not_ge hle

universe u

private lemma pendantEdge_in_cycle_traceVert_aux {k m t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {V : Type u} {H : Hypergraph V} (hK : IsKCactus k H) (hsz : H.size = m)
    (hcyc : cycleCount H = t)
    (h44a : ∀ {e : Set V}, e ∈ E(H) → EdgeInCycle H e ∨ EdgeInPendantKTree k H e)
    (h44b : ∀ (C : BergeCycle H) (v : V), v ∈ C.vertexSet →
      C.toHypergraph.degree v = 1 → H.degree v = 1)
    (hopt : ∀ {W : Type u} (G : Hypergraph W),
      IsKCactus k G → (H.IsLinear → G.IsLinear) → G.size = m → cycleCount G = t →
        largestMatchingRoot k G ≤ largestMatchingRoot k H)
    {e : Set V} (he : e ∈ E(H)) (hnc : ¬ EdgeInCycle H e) :
    IsPendantEdge k H e ∧
      ∃ w ∈ e, (∀ x ∈ e, x ≠ w → H.degree x = 1) ∧
        ∃ C : BergeCycle H, w ∈ C.traceVerts ∧ C.toHypergraph.degree w = 2 := by
  classical
  have hep : EdgeInPendantKTree k H e := (h44a he).resolve_left hnc
  obtain ⟨T, w, hT_max, heT⟩ := exists_maximal_pendantKTree_of_edge (isKGraph_of_isKCactus hK) hep
  obtain ⟨hT_pend, hT_max_prop⟩ := isMaximalPendantKTree_iff.mp hT_max
  obtain ⟨hT_tree, hT_sub, hwT, G_c, _, hVu_c, hVi_c, hEu_c, hdE_c⟩ :=
    isPendantKTree_iff.mp hT_pend
  have hw_all : ∀ g ∈ E(T), w ∈ g := by
    by_contra hnot; push Not at hnot
    obtain ⟨g, hgT, hwg⟩ := hnot
    obtain ⟨hsub, hwT', G', T', u', v', hd, hG', hT', hu', hv', φ, hφv, -, hφE⟩ :=
      isPendantKTree_iff_exists_coalesce.mp hT_pend
    let T_img := T'.image (coalesceMap u' v')
    have hT_img : IsKTree k T_img :=
      (Iso.isKTree_iff (isoImageOfInjOn T' _ (injOn_coalesceMap_disj hu' hd))).mp hT'
    have hC_coal : IsKCactus k (coalesce G' u' T' v') := (Iso.isKCactus_iff φ).mp hK
    have hcc_coal : cycleCount (coalesce G' u' T' v') = t := (Iso.cycleCount_eq φ).symm.trans hcyc
    have hVi := inter_image_coalesceMap_eq hu' hv' hd
    have hG'_cact : IsKCactus k G' :=
      ((isKCactus_iff_of_single_cut (coalesce_vertexSet G' u' T' v') hVi
        (coalesce_edgeSet G' u' T' v')).mp hC_coal).1
    have hG'_lin : H.IsLinear → G'.IsLinear := fun hlinH ↦
      ((isLinearKCactus_iff_of_single_cut (coalesce_vertexSet G' u' T' v') hVi
        (coalesce_edgeSet G' u' T' v')).mp ((Iso.isLinearKCactus_iff φ).mp ⟨hK, hlinH⟩)).1.isLinear
    have hG'_cc : cycleCount G' = t := by
      have hadd := cycleCount_eq_add_of_single_cut hC_coal.finite_vertexSet
        (coalesce_vertexSet G' u' T' v') hVi (coalesce_edgeSet G' u' T' v')
      have h0 : cycleCount T_img = 0 :=
        (cycleCount_eq_zero_iff_isAcyclic hT_img.isKGraph.finite_vertexSet).mpr hT_img.isAcyclic
      change cycleCount (coalesce G' u' T' v') = cycleCount G' + cycleCount T_img at hadd
      omega
    have hG'_ne : E(G').Nonempty := by
      obtain ⟨C⟩ := (cycleCount_pos_iff_nonempty hG'_cact.finite_vertexSet).mp (by omega)
      obtain ⟨_, _, e', hinc, _, _⟩ := C.exists_inc_edge_pair
      exact ⟨e', C.edgeSet_subset (C.mem_of_mem_inc hinc).2.2⟩
    obtain ⟨f, hfT', hf_eq⟩ : φ.mapSet g ∈ Set.image (coalesceMap u' v') '' E(T') :=
      hφE ▸ ⟨g, hgT, rfl⟩
    have hv'f : v' ∉ f := fun hmem ↦ hwg <| by
      have hu'm : u' ∈ φ.mapSet g := hf_eq ▸ ⟨v', hmem, coalesceMap_self u' v'⟩
      have hw_map : φ.apply ⟨w, hsub.1 hwT'⟩ ∈ φ.mapSet g := by rw [hφv]; exact hu'm
      exact φ.apply_mem_mapSet_iff.mp hw_map
    let W := (V ⊕ V) ⊕ ULift.{u} (Unit ⊕ (Fin T'.size × Fin (k - 1)))
    let iL : V ⊕ V → W := Sum.inl
    let iR : Unit ⊕ (Fin T'.size × Fin (k - 1)) → W := fun x ↦ Sum.inr (ULift.up x)
    have hiR : Function.Injective iR := fun _ _ h ↦ ULift.up_injective (Sum.inr_injective h)
    let G_W := G'.image iL
    let T_W := T'.image iL
    let S_W := (kStar k T'.size).image iR
    let u_W := iL u'
    let v_W := iL v'
    let s_W := iR (kStar_center k T'.size)
    let φGW : G'.Iso G_W := isoImageOfInjOn G' iL Sum.inl_injective.injOn
    let φTW : T'.Iso T_W := isoImageOfInjOn T' iL Sum.inl_injective.injOn
    let φSW : (kStar k T'.size).Iso S_W := isoImageOfInjOn (kStar k T'.size) iR hiR.injOn
    have hGW_cact : IsKCactus k G_W := (Iso.isKCactus_iff φGW).mp hG'_cact
    have hTW_tree : IsKTree k T_W := (Iso.isKTree_iff φTW).mp hT'
    have hSW_tree : IsKTree k S_W := (Iso.isKTree_iff φSW).mp (isKTree_kStar hk T'.size)
    have hGW_ne : E(G_W).Nonempty := let ⟨e', he'⟩ := hG'_ne; ⟨iL '' e', e', he', rfl⟩
    have hd_GT : Disjoint V(G_W) V(T_W) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with ⟨x, hx, h1⟩; rcases h2 with ⟨y, hy, h2⟩
      exact Set.disjoint_left.mp hd (Sum.inl_injective (h1.trans h2.symm) ▸ hx) hy
    have hd_GS : Disjoint V(G_W) V(S_W) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
      exact Sum.inl_ne_inr (h1.trans h2.symm)
    have hSW_star : IsKStarWithCenter k T'.size S_W s_W := isKStarWithCenter_iff.mpr
      ⟨hSW_tree, φSW.size_eq.symm.trans (kStar_size hk T'.size),
        ⟨_, kStar_center_mem_vertexSet k T'.size, rfl⟩, fun g' ⟨g₀, hg₀, hge⟩ ↦ by
          subst hge; obtain ⟨idx, rfl⟩ := mem_kStar_edgeSet_iff.mp hg₀
          exact ⟨_, kStar_center_mem_kStarEdge k T'.size idx, rfl⟩⟩
    have hnot_star : ¬ IsKStarWithCenter k T'.size T_W v_W := fun hstar ↦ by
      obtain ⟨y, hyf, hy⟩ := hstar.mem_of_mem_edgeSet ⟨f, hfT', rfl⟩
      exact hv'f (Sum.inl_injective hy ▸ hyf)
    have hlt := largestMatchingRoot_coalesce_kTree_lt_kStar_of_not_isKStarWithCenter hk
      (isKGraph_of_isKCactus hGW_cact) hGW_cact.isConnected hGW_ne hTW_tree φTW.size_eq.symm
      hSW_star hd_GT hd_GS ⟨u', hu', rfl⟩ ⟨v', hv', rfl⟩ hnot_star
    have hcomp : ∀ x : V ⊕ V, iL (coalesceMap u' v' x) = coalesceMap u_W v_W (iL x) := fun x ↦ by
      by_cases hxv : x = v'
      · subst hxv; simp [coalesceMap_self, u_W, v_W]
      · rw [coalesceMap_of_ne hxv, coalesceMap_of_ne fun h ↦ hxv (Sum.inl_injective h)]
    have hcoal_eq : (coalesce G' u' T' v').image iL = coalesce G_W u_W T_W v_W := by
      ext z
      · simp only [image_vertexSet, coalesce_vertexSet, Set.image_union, Set.image_image, G_W, T_W]
        rw [Set.image_congr fun x _ ↦ hcomp x]
      · simp only [image_edgeSet, coalesce_edgeSet, Set.image_union, Set.mem_union,
          Set.mem_image, G_W, T_W]
        constructor
        · rintro (⟨e₀, he₀, rfl⟩ | ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩)
          · exact Or.inl ⟨e₀, he₀, rfl⟩
          · exact Or.inr ⟨iL '' e₀, ⟨e₀, he₀, rfl⟩, by
              rw [Set.image_image, Set.image_image]
              exact Set.image_congr fun x _ ↦ (hcomp x).symm⟩
        · rintro (⟨e₀, he₀, rfl⟩ | ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩)
          · exact Or.inl ⟨e₀, he₀, rfl⟩
          · exact Or.inr ⟨coalesceMap u' v' '' e₀, ⟨e₀, he₀, rfl⟩, by
              rw [Set.image_image, Set.image_image]; exact Set.image_congr fun x _ ↦ hcomp x⟩
    have φW : (coalesce G' u' T' v').Iso (coalesce G_W u_W T_W v_W) :=
      hcoal_eq.symm ▸ isoImageOfInjOn _ iL Sum.inl_injective.injOn
    obtain ⟨hS_cact, hS_cc, hS_lin⟩ := coalesce_isKCactus_and_cycleCount hGW_cact
      (isKCactus_of_isKTree hSW_tree) ⟨u', hu', rfl⟩ hSW_star.mem_vertexSet hd_GS
    have hS_cc_eq : cycleCount (coalesce G_W u_W S_W s_W) = t := by
      have h0 : cycleCount S_W = 0 := (cycleCount_eq_zero_iff_isAcyclic
        hSW_tree.isKGraph.finite_vertexSet).mpr hSW_tree.isAcyclic
      rw [hS_cc, h0, add_zero, ← Iso.cycleCount_eq φGW, hG'_cc]
    have hS_sz_eq : (coalesce G_W u_W S_W s_W).size = m := by
      rw [coalesce_size hk (isKGraph_of_isKCactus hGW_cact) hSW_tree.isKGraph ⟨u', hu', rfl⟩
          s_W hd_GS, ← φGW.size_eq, φSW.size_eq.symm.trans (kStar_size hk T'.size),
        ← coalesce_size hk (isKGraph_of_isKCactus hG'_cact) hT'.isKGraph hu' v' hd,
        ← φ.size_eq, hsz]
    have hS_lin_imp : H.IsLinear → (coalesce G_W u_W S_W s_W).IsLinear := fun hlinH ↦
      (hS_lin.mpr ⟨⟨hGW_cact,
        ((Iso.isLinearKCactus_iff φGW).mp ⟨hG'_cact, hG'_lin hlinH⟩).isLinear⟩,
        isLinearKCactus_of_isKTree hSW_tree⟩).isLinear
    have hle := hopt (coalesce G_W u_W S_W s_W) hS_cact hS_lin_imp hS_sz_eq hS_cc_eq
    rw [← Iso.largestMatchingRoot_eq (φ.trans φW)] at hlt
    exact hlt.not_ge hle
  have hx_deg1 : ∀ g ∈ E(T), ∀ x ∈ g, x ≠ w → H.degree x = 1 := fun g hgT x hxg hxw ↦ by
    have hinc : H.incEdges x = {g} := by
      ext f; simp only [mem_incEdges_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hfH, hxf⟩ ↦ ?_, fun h ↦ h ▸ ⟨hT_sub.2 hgT, hxg⟩⟩
      have hfT : f ∈ E(T) := by_contra fun hf_not ↦
        hxw (Set.mem_singleton_iff.mp ((isPendantKTree_iff_complement.mp hT_pend).2.2.2.2 f
          ⟨hfH, hf_not⟩ ⟨hxf, T.mem_vertexSet_of_mem_edgeSet hgT hxg⟩))
      by_contra hfg
      exact hxw (hT_tree.isLinear.inter_subsingleton hfT hgT hfg ⟨hw_all f hfT, hw_all g hgT⟩
        ⟨hxf, hxg⟩).symm
    rw [degree_def, hinc, Set.ncard_singleton]
  have hpe : IsPendantEdge k H e := by
    refine isPendantEdge_iff.mpr ⟨he, ?_⟩
    have hsub : e \ {w} ⊆ {x ∈ e | H.degree x = 1} :=
      fun x ⟨hxe, hxw⟩ ↦ ⟨hxe, hx_deg1 e heT x hxe hxw⟩
    have hef := hK.isUniform.finite_of_mem he
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (hw_all e heT)) hef
    rw [Set.ncard_singleton, hK.isUniform.ncard_eq he] at hadd
    have hle := Set.ncard_le_ncard hsub (hef.subset fun _ h ↦ h.1)
    omega
  have h_ex_cyc : ∃ C : BergeCycle H, w ∈ C.vertexSet := by
    by_contra hno_cyc; push Not at hno_cyc
    have hwG : w ∈ V(G_c) := (hVi_c.symm ▸ Set.mem_singleton w : w ∈ V(G_c) ∩ V(T)).1
    have hG_cact : IsKCactus k G_c := ((isKCactus_iff_of_single_cut hVu_c hVi_c hEu_c).mp hK).1
    have hG_cc : cycleCount G_c = t := by
      have hadd := cycleCount_eq_add_of_single_cut hK.finite_vertexSet hVu_c hVi_c hEu_c
      have h0 : cycleCount T = 0 :=
        (cycleCount_eq_zero_iff_isAcyclic hT_tree.isKGraph.finite_vertexSet).mpr hT_tree.isAcyclic
      omega
    have hG_ne : E(G_c).Nonempty := by
      obtain ⟨C⟩ := (cycleCount_pos_iff_nonempty hG_cact.finite_vertexSet).mp (by omega)
      obtain ⟨_, _, e', hinc, _, _⟩ := C.exists_inc_edge_pair
      exact ⟨e', C.edgeSet_subset (C.mem_of_mem_inc hinc).2.2⟩
    obtain ⟨f, hfG, hwf⟩ := exists_mem_edgeSet_of_mem_vertexSet hG_cact.isConnected
      (hG_cact.isUniform.hasNonemptyEdges (by omega)) hG_ne hwG
    have hfH : f ∈ E(H) := hEu_c ▸ Or.inl hfG
    have hf_notT : f ∉ E(T) := Set.disjoint_left.mp hdE_c hfG
    have hf_nc : ¬ EdgeInCycle H f := fun h ↦
      let ⟨C, hfC⟩ := edgeInCycle_iff.mp h; hno_cyc C (Set.mem_sUnion_of_mem hwf hfC)
    obtain ⟨T₁, v₁, hT₁_pend, hfT₁⟩ := edgeInPendantKTree_iff.mp ((h44a hfH).resolve_left hf_nc)
    obtain ⟨hT₁_tree, hT₁_sub, hv₁T₁, -⟩ := isPendantKTree_iff.mp hT₁_pend
    by_cases hv₁w : v₁ = w
    · have hwT₁ : w ∈ V(T₁) := hv₁w ▸ hv₁T₁
      let T' := unionDisjoint T T₁
      have hT'_k : IsKGraph k T' := hT_tree.isKGraph.unionDisjoint hT₁_tree.isKGraph
      have hT'_sub : T'.IsSubhypergraph H :=
        ⟨by rw [unionDisjoint_vertexSet]; exact Set.union_subset hT_sub.1 hT₁_sub.1,
         by rw [unionDisjoint_edgeSet]; exact Set.union_subset hT_sub.2 hT₁_sub.2⟩
      have hT'_conn : T'.IsConnected := by
        have hsubT : T.IsSubhypergraph T' :=
          ⟨by rw [unionDisjoint_vertexSet]; exact Set.subset_union_left,
           by rw [unionDisjoint_edgeSet]; exact Set.subset_union_left⟩
        have hsubT₁ : T₁.IsSubhypergraph T' :=
          ⟨by rw [unionDisjoint_vertexSet]; exact Set.subset_union_right,
           by rw [unionDisjoint_edgeSet]; exact Set.subset_union_right⟩
        have hreach : ∀ x ∈ V(T'), T'.VertReachable x w := fun x hx ↦
          (unionDisjoint_vertexSet T T₁ ▸ hx).elim
            (fun hxT ↦ (hT_tree.isConnected.2 hxT hwT).of_isSubhypergraph hsubT)
            (fun hxT₁ ↦ (hT₁_tree.isConnected.2 hxT₁ hwT₁).of_isSubhypergraph hsubT₁)
        exact ⟨⟨w, unionDisjoint_vertexSet T T₁ ▸ Or.inl hwT⟩,
          fun x hx y hy ↦ (hreach x hx).trans (hreach y hy).symm⟩
      have hT'_acyc : T'.IsAcyclic := fun a p hp ↦ by
        have hallT₁ : ∀ g ∈ p.edges, g ∈ E(T₁) := fun g hgp ↦ by
          refine (unionDisjoint_edgeSet T T₁ ▸ p.mem_edgeSet_of_mem_edges hgp).resolve_left
            fun hgT ↦ ?_
          obtain ⟨x, hxp, y, hyp, hxy, hxg, hyg⟩ := p.exists_mem_vertices_of_mem_edges hgp
          obtain ⟨z, hzp, hzg, hzw⟩ : ∃ z ∈ p.vertices, z ∈ g ∧ z ≠ w :=
            if hxw : x = w then ⟨y, hyp, hyg, fun hyw ↦ hxy (hxw.trans hyw.symm)⟩
            else ⟨x, hxp, hxg, hxw⟩
          have hdeg2 := two_le_degree_of_mem_isCycle_vertices hT'_k.finite_vertexSet hp hzp
          have hsub_deg : T'.degree z ≤ H.degree z := by
            rw [degree_def, degree_def]
            exact Set.ncard_le_ncard (fun g' ⟨hg', hzg'⟩ ↦ ⟨hT'_sub.2 hg', hzg'⟩)
              (H.finite_incEdges hK.finite_vertexSet z)
          have hdeg1 := hx_deg1 g hgT z hzg hzw
          omega
        have haT₁ : a ∈ V(T₁) := by
          cases p with
          | nil _ => simp at hp
          | cons g _ ha _ _ _ =>
            exact T₁.mem_vertexSet_of_mem_edgeSet (hallT₁ g (.head _)) ha
        exact hT₁_tree.isAcyclic (liftWalkEdges p haT₁ hallT₁)
          (liftWalkEdges_isCycle p haT₁ hallT₁ hp)
      have hT'_tree : IsKTree k T' :=
        isKTree_iff.mpr ⟨hT'_k, hT'_conn, hT'_k.hasNonemptyEdges (by omega), hT'_acyc⟩
      have hT'_pend : IsPendantKTree k H T' w := isPendantKTree_iff_complement.mpr
        ⟨isKGraph_of_isKCactus hK, hT'_tree, hT'_sub, unionDisjoint_vertexSet T T₁ ▸ Or.inl hwT,
          fun g ⟨hgH, hgT'⟩ x ⟨hxg, hxT'⟩ ↦
            let hg' : g ∉ E(T) ∪ E(T₁) := fun hm ↦ hgT' (unionDisjoint_edgeSet T T₁ ▸ hm)
            (unionDisjoint_vertexSet T T₁ ▸ hxT').elim
              (fun hxT ↦ (isPendantKTree_iff_complement.mp hT_pend).2.2.2.2 g
                ⟨hgH, fun hm ↦ hg' (Or.inl hm)⟩ ⟨hxg, hxT⟩)
              (fun hxT₁ ↦ hv₁w ▸ (isPendantKTree_iff_complement.mp hT₁_pend).2.2.2.2 g
                ⟨hgH, fun hm ↦ hg' (Or.inr hm)⟩ ⟨hxg, hxT₁⟩)⟩
      have hEq := hT_max_prop T' w hT'_pend
        ⟨by rw [unionDisjoint_vertexSet]; exact Set.subset_union_left,
         by rw [unionDisjoint_edgeSet]; exact Set.subset_union_left⟩
      exact hf_notT (hEq ▸ (unionDisjoint_edgeSet T T₁ ▸ Or.inr hfT₁ : f ∈ E(T')))
    · have hwT₁ : w ∈ V(T₁) := T₁.mem_vertexSet_of_mem_edgeSet hfT₁ hwf
      have hsub_E : E(T) ⊆ E(T₁) := fun g hgT ↦ by_contra fun hgT₁ ↦ (Ne.symm hv₁w) <|
        Set.mem_singleton_iff.mp ((isPendantKTree_iff_complement.mp hT₁_pend).2.2.2.2 g
          ⟨hT_sub.2 hgT, hgT₁⟩ ⟨hw_all g hgT, hwT₁⟩)
      have hsub_V : V(T) ⊆ V(T₁) := fun x hxT ↦ by
        obtain ⟨g, hgT, hxg⟩ := exists_mem_edgeSet_of_mem_vertexSet hT_tree.isConnected
          (hT_tree.isKGraph.hasNonemptyEdges (by omega)) ⟨e, heT⟩ hxT
        exact T₁.mem_vertexSet_of_mem_edgeSet (hsub_E hgT) hxg
      have hEq := hT_max_prop T₁ v₁ hT₁_pend ⟨hsub_V, hsub_E⟩
      exact hf_notT (hEq ▸ hfT₁)
  obtain ⟨C, hwC⟩ := h_ex_cyc
  have hw_tr : w ∈ C.traceVerts := by_contra fun hnot ↦ by
    have hdeg1 : H.degree w = 1 :=
      h44b C w hwC (hK.degree_toHypergraph_eq_one ⟨hwC, hnot⟩)
    obtain ⟨ec, hecC, hwec⟩ := BergeCycle.mem_vertexSet_iff.mp hwC
    have hne : ec ≠ e := fun h ↦ hnc (edgeInCycle_iff.mpr ⟨C, h ▸ hecC⟩)
    have hsub : ({ec, e} : Set (Set V)) ⊆ H.incEdges w := by
      rintro g (hg | hg)
      · exact hg ▸ ⟨C.edgeSet_subset hecC, hwec⟩
      · exact hg ▸ ⟨he, hw_all e heT⟩
    have hle := Set.ncard_le_ncard hsub (H.finite_incEdges hK.finite_vertexSet w)
    rw [Set.ncard_pair hne, ← degree_def, hdeg1] at hle; omega
  exact ⟨hpe, w, hw_all e heT, hx_deg1 e heT, C, hw_tr, hK.degree_toHypergraph_eq_two hw_tr⟩

/-- In a maximizing `k`-cactus with at least one cycle (`2 ≤ k`, `1 ≤ m`, `1 ≤ t`), every
non-cycle hyperedge is a pendant edge whose unique non-leaf vertex is a degree-`2` trace vertex of
some cycle. -/
theorem isMaxKCactus_pendantEdge_in_cycle_traceVert {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ht : 1 ≤ t) {H : Hypergraph V} (hmax : IsMaxKCactus k m t H) {e : Set V} (he : e ∈ E(H))
    (hnc : ¬ EdgeInCycle H e) :
    IsPendantEdge k H e ∧
      ∃ w ∈ e, (∀ x ∈ e, x ≠ w → H.degree x = 1) ∧
        ∃ C : BergeCycle H, w ∈ C.traceVerts ∧ C.toHypergraph.degree w = 2 :=
  pendantEdge_in_cycle_traceVert_aux hk ht hmax.1 hmax.2.1 hmax.2.2.1
    (fun he' ↦ isMaxKCactus_edge_in_cycle_or_pendantKTree hk hm hmax he')
    (fun _ _ hv h ↦ isMaxKCactus_degree_eq_one_of_cycle_degree_eq_one hk hm hmax hv h)
    (fun _ hC _ hsz hcyc ↦ hmax.le_of_isKCactus (by omega) hm hC hsz hcyc) he hnc

/-- In a maximizing linear `k`-cactus with at least one cycle (`2 ≤ k`, `1 ≤ m`, `1 ≤ t`), every
non-cycle hyperedge is a pendant edge whose unique non-leaf vertex is a degree-`2` trace vertex of
some cycle. -/
theorem isMaxLinearKCactus_pendantEdge_in_cycle_traceVert {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ht : 1 ≤ t) {H : Hypergraph V} (hmax : IsMaxLinearKCactus k m t H) {e : Set V}
    (he : e ∈ E(H)) (hnc : ¬ EdgeInCycle H e) :
    IsPendantEdge k H e ∧
      ∃ w ∈ e, (∀ x ∈ e, x ≠ w → H.degree x = 1) ∧
        ∃ C : BergeCycle H, w ∈ C.traceVerts ∧ C.toHypergraph.degree w = 2 :=
  pendantEdge_in_cycle_traceVert_aux hk ht hmax.1.isKCactus hmax.2.1 hmax.2.2.1
    (fun he' ↦ isMaxLinearKCactus_edge_in_cycle_or_pendantKTree hk hm hmax he')
    (fun _ _ hv h ↦ isMaxLinearKCactus_degree_eq_one_of_cycle_degree_eq_one hk hm hmax hv h)
    (fun _ hC hlin hsz hcyc ↦
      hmax.le_of_isLinearKCactus (by omega) hm ⟨hC, hlin hmax.1.isLinear⟩ hsz hcyc) he hnc

end StructuralLemma

/-! ### Section 3: Unique Extremal `k`-Cactus Theorem in `Ca_k(m, t)` -/

section ExtremalKCactusTheorem

variable {V : Type*}

/-- For `3 ≤ k`, the extremal `k`-cactus `extCactus k m 0` is isomorphic to `kStar k m`. -/
theorem extCactus_zero_iso_kStar {k m : ℕ} (hk : 3 ≤ k) :
    Nonempty ((extCactus k m 0).Iso (kStar k m)) := by
  have hT := isKTree_kStar (by omega : 2 ≤ k) m
  have hcyc : cycleCount (kStar k m) = 0 :=
    (cycleCount_eq_zero_iff_isAcyclic hT.isKGraph.finite_vertexSet).mpr hT.isAcyclic
  obtain ⟨φ⟩ := iso_extCactus_of_prop hk (isKCactus_of_isKTree hT) (kStar_size (by omega) m)
    hcyc (kStar_center_mem_vertexSet k m)
    ((ncard_pendantEdges_at_center_kStar (by omega) m).trans (by simp))
    fun C ↦ by
      rcases C.exists_eq_ofWalk with ⟨_, w, hw, _⟩
      exact (hT.isAcyclic _ hw).elim
  exact ⟨φ.symm⟩

private lemma cycle_adj_reflTransGen_of_isMaxKCactus {k m t : ℕ} (hk : 3 ≤ k) (hm : 4 ≤ m)
    (ht : 1 ≤ t) {H : Hypergraph V} (hmax : IsMaxKCactus k m t H) (C₁ C₂ : BergeCycle H) :
    Relation.ReflTransGen
      (fun A B : BergeCycle H ↦ A ≠ B ∧ (A.vertexSet ∩ B.vertexSet).Nonempty) C₁ C₂ := by
  let AdjCyc : BergeCycle H → BergeCycle H → Prop :=
    fun A B ↦ A ≠ B ∧ (A.vertexSet ∩ B.vertexSet).Nonempty
  have hstep : ∀ {a b : V} (p : H.Walk a b), (∀ e ∈ p.edges, EdgeInCycle H e) →
      ∀ A B : BergeCycle H, a ∈ A.vertexSet → b ∈ B.vertexSet →
        Relation.ReflTransGen AdjCyc A B := by
    intro a b p; induction p with
    | nil _ =>
      intro _ A B haA haB
      by_cases hAB : A = B
      · exact hAB ▸ Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hAB, _, haA, haB⟩
    | @cons x y b e _ hx hy _ q ih =>
      intro hall A B hxA hbB
      obtain ⟨C, heC⟩ := edgeInCycle_iff.mp (hall e (.head _))
      have hxC : x ∈ C.vertexSet := Set.mem_sUnion_of_mem hx heC
      have hyC : y ∈ C.vertexSet := Set.mem_sUnion_of_mem hy heC
      have hAC : Relation.ReflTransGen AdjCyc A C := by
        by_cases h : A = C
        · exact h ▸ Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨h, x, hxA, hxC⟩
      exact hAC.trans (ih (fun f hf ↦ hall f (.tail _ hf)) C B hyC hbB)
  obtain ⟨a, _, _, hinc₁, _, _⟩ := C₁.exists_inc_edge_pair
  obtain ⟨b, _, _, hinc₂, _, _⟩ := C₂.exists_inc_edge_pair
  have haC₁ : a ∈ C₁.vertexSet := C₁.traceVerts_subset_vertexSet (C₁.mem_of_mem_inc hinc₁).2.1
  have hbC₂ : b ∈ C₂.vertexSet := C₂.traceVerts_subset_vertexSet (C₂.mem_of_mem_inc hinc₂).2.1
  obtain ⟨p, hp⟩ := (H.isConnected_iff_exists_isPath.mp hmax.1.isConnected).2
    (C₁.vertexSet_subset haC₁) (C₂.vertexSet_subset hbC₂)
  refine hstep p (fun e hep ↦ by_contra fun hnc ↦ ?_) C₁ C₂ haC₁ hbC₂
  obtain ⟨_, w, _, hx_deg1, _⟩ :=
    isMaxKCactus_pendantEdge_in_cycle_traceVert (by omega) (by omega) ht hmax
      (p.mem_edgeSet_of_mem_edges hep) hnc
  obtain ⟨x, y, _, hx, hy, hxy, q₁, q₂, hp_eq, he_not_q₁⟩ := split_walk_at_edge p hep
  have h_two_inc : ∀ {z : V} {e₁ e₂ : Set V},
      e₁ ∈ H.incEdges z → e₂ ∈ H.incEdges z → e₁ ≠ e₂ → H.degree z = 1 → False := by
    intro z e₁ e₂ h₁ h₂ hne hdz
    have hle := Set.ncard_le_ncard
      (fun g (hg : g ∈ ({e₁, e₂} : Set (Set V))) ↦ hg.elim (· ▸ h₁) (· ▸ h₂))
      (H.finite_incEdges hmax.1.finite_vertexSet z)
    rw [Set.ncard_pair hne, ← degree_def, hdz] at hle; omega
  have hdeg_end : ∀ {z : V} {D : BergeCycle H},
      z ∈ D.vertexSet → H.degree z = 1 → e ∈ H.incEdges z → False := fun {z D} hzD hdz hze ↦ by
    obtain ⟨ec, hecD, hzec⟩ := BergeCycle.mem_vertexSet_iff.mp hzD
    exact h_two_inc ⟨D.edgeSet_subset hecD, hzec⟩ hze
      (fun h ↦ hnc (edgeInCycle_iff.mpr ⟨D, h ▸ hecD⟩)) hdz
  by_cases hxw : x = w
  · have hdy := hx_deg1 y hy (fun h ↦ hxy (hxw.trans h.symm))
    cases hq₂ : q₂ with
    | nil _ => exact hdeg_end hbC₂ hdy ⟨p.mem_edgeSet_of_mem_edges hep, hy⟩
    | cons f hf hy' _ _ r =>
      have hed := hp.2
      rw [hp_eq, Walk.edges_append, Walk.edges_cons, hq₂, Walk.edges_cons,
        List.nodup_append, List.nodup_cons] at hed
      exact h_two_inc ⟨p.mem_edgeSet_of_mem_edges hep, hy⟩ ⟨hf, hy'⟩
        (fun h ↦ hed.2.1.1 (by simp [h])) hdy
  · have hdx := hx_deg1 x hx hxw
    rcases Nat.eq_zero_or_pos q₁.length with hq0 | hqpos
    · cases q₁ with
      | nil _ => exact hdeg_end haC₁ hdx ⟨p.mem_edgeSet_of_mem_edges hep, hx⟩
      | cons _ _ _ _ _ _ => simp at hq0
    · obtain ⟨f, hfq₁, hxf⟩ := walk_exists_last_edge q₁ hqpos
      exact h_two_inc ⟨p.mem_edgeSet_of_mem_edges hep, hx⟩
        ⟨q₁.mem_edgeSet_of_mem_edges hfq₁, hxf⟩ (fun h ↦ he_not_q₁ (h ▸ hfq₁)) hdx

/-- Every maximizing `k`-cactus in `Ca_k(m, t)` (`3 ≤ k`, `4 ≤ m`, `0 ≤ t`) is isomorphic to
`extCactus k m t`. -/
theorem isMaxKCactus_iso_extCactus {k m t : ℕ} (hk : 3 ≤ k) (hm : 4 ≤ m) {H : Hypergraph V}
    (hmax : IsMaxKCactus k m t H) : Nonempty (H.Iso (extCactus k m t)) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hT := isKTree_of_isKCactus_cycleCount_zero (by omega) hmax.1 hmax.2.2.1
    obtain ⟨ψ⟩ := extCactus_zero_iso_kStar (m := m) hk
    have hle1 : largestMatchingRoot k (kStar k m) ≤ largestMatchingRoot k H := by
      rw [← Iso.largestMatchingRoot_eq ψ]
      exact hmax.le_of_isKCactus (by omega) (by omega) (isKCactus_extCactus hk m 0)
        (extCactus_size hk (by simp)) (extCactus_cycleCount hk m 0)
    have hle2 := largestMatchingRoot_kTree_le_kStar (by omega) hT hmax.2.1
    obtain ⟨φ⟩ := (largestMatchingRoot_kTree_eq_kStar_iff (by omega) hT hmax.2.1).mp
      (le_antisymm hle2 hle1)
    exact ⟨φ.trans ψ.symm⟩
  · have hA2 : ∀ C : BergeCycle H, C.length = 2 := isMaxKCactus_cycle_length_eq_two hk hm hmax
    have hnc_pe : ∀ {e : Set V}, IsPendantEdge k H e → ¬ EdgeInCycle H e := fun hpe h ↦
      let ⟨C, heC⟩ := edgeInCycle_iff.mp h
      not_isPendantEdge_of_mem_two_cycle hmax.1 (hA2 C) heC hpe
    have h_ex_hub : ∃ u ∈ V(H), (∀ C : BergeCycle H, C.toHypergraph.degree u = 2) ∧
        ∀ e : Set V, IsPendantEdge k H e → u ∈ e := by
      rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
      · obtain ⟨C₀, hC₀⟩ := unique_cycle_of_cycleCount_eq_one hmax.1.finite_vertexSet hmax.2.2.1
        have hEfin := H.finite_edgeSet_of_finite_vertexSet hmax.1.finite_vertexSet
        have hlt_ncard : C₀.edgeSet.ncard < E(H).ncard := by
          rw [← BergeCycle.length_def, hA2 C₀, ← size_def, hmax.2.1]; omega
        have hdiff_ne : (E(H) \ C₀.edgeSet).Nonempty := (Set.ncard_pos hEfin.sdiff).mp <| by
          have := Set.ncard_sdiff_add_ncard_of_subset C₀.edgeSet_subset hEfin; omega
        obtain ⟨e₀, he₀, he₀C₀⟩ := hdiff_ne
        have hnc₀ : ¬ EdgeInCycle H e₀ := fun h ↦
          let ⟨C, hC⟩ := edgeInCycle_iff.mp h; he₀C₀ (hC₀ C ▸ hC)
        obtain ⟨_, u, hue₀, _, C₁, hu_tr₁, hu_deg₁⟩ :=
          isMaxKCactus_pendantEdge_in_cycle_traceVert (by omega) (by omega) ht hmax he₀ hnc₀
        have hu_tr : u ∈ C₀.traceVerts := hC₀ C₁ ▸ hu_tr₁
        refine ⟨u, H.mem_vertexSet_of_mem_edgeSet he₀ hue₀, fun C ↦ hC₀ C ▸ hC₀ C₁ ▸ hu_deg₁,
          fun e hpe ↦ by_contra fun hue ↦ ?_⟩
        obtain ⟨_, w, hwe, _, C₂, hw_tr₂, _⟩ := isMaxKCactus_pendantEdge_in_cycle_traceVert
          (by omega) (by omega) ht hmax (isPendantEdge_iff.mp hpe).1 (hnc_pe hpe)
        obtain ⟨hC', hsz', hcc', hlt⟩ := shiftHypergraph_twoCycle_isKCactus_and_lt hk hmax.1
          (hA2 C₀) hu_tr (hC₀ C₂ ▸ hw_tr₂) (fun h ↦ hue (h ▸ hwe)) ⟨he₀, hue₀⟩ he₀C₀
          ⟨(isPendantEdge_iff.mp hpe).1, hwe⟩ (fun h ↦ hnc_pe hpe (edgeInCycle_iff.mpr ⟨C₀, h⟩))
        exact hlt.not_ge (hmax.le_of_isKCactus (by omega) (by omega) hC'
          (hsz'.trans hmax.2.1) (hcc'.trans hmax.2.2.1))
      · have hfin : Finite (BergeCycle H) := BergeCycle.finite hmax.1.finite_vertexSet
        let instF : Fintype (BergeCycle H) := Fintype.ofFinite _
        obtain ⟨C₁, C₂, hC12⟩ := (@Fintype.one_lt_card_iff (BergeCycle H) instF).mp (by
          rw [← @Nat.card_eq_fintype_card (BergeCycle H) instF, ← cycleCount_def, hmax.2.2.1]
          omega)
        let AdjCyc : BergeCycle H → BergeCycle H → Prop :=
          fun A B ↦ A ≠ B ∧ (A.vertexSet ∩ B.vertexSet).Nonempty
        have h12 := cycle_adj_reflTransGen_of_isMaxKCactus hk hm ht hmax C₁ C₂
        have ⟨C₂', hAdj⟩ : ∃ C₂', AdjCyc C₁ C₂' := by
          induction h12 with
          | refl => exact (hC12 rfl).elim
          | @tail A B _ hAB ih => exact if h1A : C₁ = A then ⟨B, h1A ▸ hAB⟩ else ih h1A
        obtain ⟨u, hu₁, hu₂⟩ := hAdj.2
        have hdeg_C₁₂ := isMaxKCactus_common_cycle_vertex_degree_two (by omega) (by omega) hmax
          hAdj.1 hu₁ hu₂
        have hdeg_u : ∀ C : BergeCycle H, u ∈ C.vertexSet → C.toHypergraph.degree u = 2 :=
          fun C huC ↦ if h : C = C₁ then h ▸ hdeg_C₁₂.1 else
            (isMaxKCactus_common_cycle_vertex_degree_two (by omega) (by omega) hmax h huC hu₁).1
        have hA3 : ∀ C : BergeCycle H, C.toHypergraph.degree u = 2 := fun C ↦ by
          by_cases huC : u ∈ C.vertexSet
          · exact hdeg_u C huC
          · exfalso
            have hex_step : ∀ {B : BergeCycle H}, Relation.ReflTransGen AdjCyc C₁ B →
                u ∉ B.vertexSet →
                ∃ C₃ C₄ : BergeCycle H, u ∈ C₃.vertexSet ∧ u ∉ C₄.vertexSet ∧ AdjCyc C₃ C₄ := by
              intro B hB hnotB
              induction hB with
              | refl => exact (hnotB hu₁).elim
              | @tail A D _ hAD ih =>
                exact if huA : u ∈ A.vertexSet then ⟨A, D, huA, hnotB, hAD⟩ else ih huA
            obtain ⟨C₃, C₄, hu₃, hu₄, hAdj34⟩ :=
              hex_step (cycle_adj_reflTransGen_of_isMaxKCactus hk hm ht hmax C₁ C) huC
            obtain ⟨z, hz₃, hz₄⟩ := hAdj34.2
            have hz_deg3 := (isMaxKCactus_common_cycle_vertex_degree_two (by omega) (by omega)
              hmax hAdj34.1 hz₃ hz₄).1
            obtain ⟨C_o, hu_Co, hCo3⟩ : ∃ C_o : BergeCycle H, u ∈ C_o.vertexSet ∧ C_o ≠ C₃ :=
              if h31 : C₃ = C₁ then ⟨C₂', hu₂, h31 ▸ hAdj.1.symm⟩ else ⟨C₁, hu₁, Ne.symm h31⟩
            obtain ⟨e, he_Co, hue⟩ := BergeCycle.mem_vertexSet_iff.mp hu_Co
            obtain ⟨f, hf_C₄, hzf⟩ := BergeCycle.mem_vertexSet_iff.mp hz₄
            obtain ⟨hC', hsz', hcc', hlt⟩ := shiftHypergraph_twoCycle_isKCactus_and_lt hk hmax.1
              (hA2 C₃) (mem_traceVerts_of_degree_toHypergraph_eq_two hmax.1 (hdeg_u C₃ hu₃))
              (mem_traceVerts_of_degree_toHypergraph_eq_two hmax.1 hz_deg3)
              (fun h ↦ hu₄ (h ▸ hz₄)) ⟨C_o.edgeSet_subset he_Co, hue⟩
              (Set.disjoint_left.mp (hmax.1.disjoint_edgeSet_of_ne hCo3) he_Co)
              ⟨C₄.edgeSet_subset hf_C₄, hzf⟩
              (Set.disjoint_left.mp (hmax.1.disjoint_edgeSet_of_ne hAdj34.1.symm) hf_C₄)
            exact hlt.not_ge (hmax.le_of_isKCactus (by omega) (by omega) hC'
              (hsz'.trans hmax.2.1) (hcc'.trans hmax.2.2.1))
        refine ⟨u, C₁.vertexSet_subset hu₁, hA3, fun e hpe ↦ by_contra fun hue ↦ ?_⟩
        obtain ⟨_, w, hwe, _, C, hw_tr, _⟩ := isMaxKCactus_pendantEdge_in_cycle_traceVert
          (by omega) (by omega) ht hmax (isPendantEdge_iff.mp hpe).1 (hnc_pe hpe)
        obtain ⟨C', hC'C⟩ : ∃ C' : BergeCycle H, C' ≠ C :=
          if h : C = C₁ then ⟨C₂, h ▸ hC12.symm⟩ else ⟨C₁, Ne.symm h⟩
        have huC' : u ∈ C'.vertexSet := C'.traceVerts_subset_vertexSet
          (mem_traceVerts_of_degree_toHypergraph_eq_two hmax.1 (hA3 C'))
        obtain ⟨f, hfC', huf⟩ := BergeCycle.mem_vertexSet_iff.mp huC'
        obtain ⟨hC_sh, hsz_sh, hcc_sh, hlt⟩ := shiftHypergraph_twoCycle_isKCactus_and_lt hk hmax.1
          (hA2 C) (mem_traceVerts_of_degree_toHypergraph_eq_two hmax.1 (hA3 C)) hw_tr
          (fun h ↦ hue (h ▸ hwe)) ⟨C'.edgeSet_subset hfC', huf⟩
          (Set.disjoint_left.mp (hmax.1.disjoint_edgeSet_of_ne hC'C) hfC')
          ⟨(isPendantEdge_iff.mp hpe).1, hwe⟩ (fun h ↦ hnc_pe hpe (edgeInCycle_iff.mpr ⟨C, h⟩))
        exact hlt.not_ge (hmax.le_of_isKCactus (by omega) (by omega) hC_sh
          (hsz_sh.trans hmax.2.1) (hcc_sh.trans hmax.2.2.1))
    obtain ⟨u, huV, hA3, hA4⟩ := h_ex_hub
    let P : Set (Set V) := {e ∈ E(H) | IsPendantEdge k H e ∧ u ∈ e}
    let ECyc : Set (Set V) := ⋃ C : BergeCycle H, C.edgeSet
    have hP_eq : P = E(H) \ ECyc := by
      ext e; simp only [P, ECyc, Set.mem_sep_iff, Set.mem_sdiff, Set.mem_iUnion]
      refine ⟨fun ⟨he, hpe, _⟩ ↦ ⟨he, fun ⟨C, heC⟩ ↦
          not_isPendantEdge_of_mem_two_cycle hmax.1 (hA2 C) heC hpe⟩,
        fun ⟨he, hnc⟩ ↦ ?_⟩
      obtain ⟨hpe, _⟩ := isMaxKCactus_pendantEdge_in_cycle_traceVert
        (by omega) (by omega) ht hmax he (by rwa [edgeInCycle_iff])
      exact ⟨he, hpe, hA4 e hpe⟩
    have hpend : P.ncard = m - 2 * t := by
      have hEfin := H.finite_edgeSet_of_finite_vertexSet hmax.1.finite_vertexSet
      have hsub : ECyc ⊆ E(H) := Set.iUnion_subset fun C ↦ C.edgeSet_subset
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hEfin
      rw [← hP_eq, cycle_union_ncard_eq hmax.1 hmax.2.2.1 hA2, ← size_def, hmax.2.1] at hadd
      omega
    exact iso_extCactus_of_prop hk hmax.1 hmax.2.1 hmax.2.2.1 huV hpend
      fun C ↦ ⟨hA2 C, hA3 C⟩

/-- Every `k`-cactus `H` in `Ca_k(m, t)` (`3 ≤ k`, `4 ≤ m`, `0 ≤ t`) satisfies
`λ(H) ≤ λ(extCactus k m t)`. -/
theorem largestMatchingRoot_le_extCactus_of_four_le {k m t : ℕ} (hk : 3 ≤ k) (hm : 4 ≤ m)
    {H : Hypergraph V} (hK : IsKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    largestMatchingRoot k H ≤ largestMatchingRoot k (extCactus k m t) := by
  obtain ⟨Hmax, hmax⟩ := exists_isMaxKCactus (by omega) (by omega) ⟨H, hK, hsz, hcyc⟩
  obtain ⟨φ⟩ := isMaxKCactus_iso_extCactus hk hm hmax
  rw [← Iso.largestMatchingRoot_eq φ]
  exact hmax.le_of_isKCactus (by omega) (by omega) hK hsz hcyc

/-- Equality holds in `λ(H) ≤ λ(extCactus k m t)` for `H ∈ Ca_k(m, t)` (`3 ≤ k`, `4 ≤ m`,
`0 ≤ t`) if and only if `H` is isomorphic to `extCactus k m t`. -/
theorem largestMatchingRoot_eq_extCactus_iff_of_four_le {k m t : ℕ} (hk : 3 ≤ k) (hm : 4 ≤ m)
    {H : Hypergraph V} (hK : IsKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    largestMatchingRoot k H = largestMatchingRoot k (extCactus k m t) ↔
      Nonempty (H.Iso (extCactus k m t)) := by
  refine ⟨fun heq ↦ isMaxKCactus_iso_extCactus hk hm ⟨hK, hsz, hcyc, fun G hGK hGsz hGcyc ↦ ?_⟩,
    fun ⟨φ⟩ ↦ Iso.largestMatchingRoot_eq φ⟩
  exact (largestMatchingRoot_le_extCactus_of_four_le hk hm hGK hGsz hGcyc).trans_eq heq.symm

end ExtremalKCactusTheorem

end Papers.arxiv_2605_14882
