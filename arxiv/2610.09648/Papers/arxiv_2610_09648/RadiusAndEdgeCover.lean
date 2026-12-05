module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.RootedOrientations
public import Papers.arxiv_2610_09648.CentralCore
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Minimum-Radius Orientation and Edge-Covering Diameter Bound (`arXiv:2610.09648`)

Proves Theorem 3.2 for finite connected bridgeless multigraphs via
`rootedOrient` (`RootedOrientations`), and Lemma 2.5 reducing an edge
of covering radius at most `R` to a strong orientation of diameter at most `2 * R ^ 2 + 4 * R + 1`,
in Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.thm_radius`: every finite connected bridgeless multigraph `J` with
  `J.ecc z ≤ R` has a strong orientation with `dist z x ≤ R * (R + 1)` and `dist x z ≤ R * (R + 1)`.
* `Papers.arxiv_2610_09648.lem_edge_cover`: if an edge of a finite connected bridgeless simple
  graph `G` has covering radius at most `R`, then `G` admits a strong orientation of diameter at
  most `2 * R ^ 2 + 4 * R + 1` (and `G.orientedDiam ≤ 2 * R ^ 2 + 4 * R + 1`).

## Source correspondence

* `new.tex`, Section 2 (`\label{lem:edge-cover}`, lines 146–152)
  and Section 3 (`\label{thm:radius}`, lines 174–176).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2

section RadiusTheorem
variable {α β : Type*}

private def delLoops (J : Graph α β) : Graph α β :=
  J.deleteEdges {e | ∃ x, J.IsLoopAt e x}

private lemma delLoops_le (J : Graph α β) : delLoops J ≤ J :=
  Graph.deleteEdges_le

private lemma delLoops_loopless (J : Graph α β) : (delLoops J).Loopless :=
  ⟨fun e x h ↦ by
    change (delLoops J).IsLink e x x at h
    rw [delLoops, Graph.deleteEdges_isLink] at h
    exact h.2 ⟨x, h.1⟩⟩

private lemma delLoops_edgeSet (J : Graph α β) :
    E(delLoops J) = E(J) \ {e | ∃ x, J.IsLoopAt e x} :=
  Graph.edgeSet_deleteEdges J _

private lemma walk_isPath_delLoops_edges {J : Graph α β} {u v : α} (p : J.Walk u v)
    (hp : p.IsPath) : ∀ e ∈ p.edges, e ∈ E(delLoops J) := by
  intro e he
  obtain ⟨a, b, hab, p₁, p₂, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
  rw [delLoops_edgeSet, mem_sdiff, mem_ofPred_eq]
  refine ⟨hab.edge_mem, fun ⟨x, hx⟩ ↦ ?_⟩
  have hnd := hp.support_nodup
  rw [Graph.Walk.support_append, Graph.Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
  have hne : a ≠ b := hnd.2.2 a p₁.end_mem_support b p₂.start_mem_support
  rcases hab.eq_and_eq_or_eq_and_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl

private lemma delLoops_connected {J : Graph α β} (hconn : J.Connected) :
    (delLoops J).Connected := by
  refine Graph.connected_iff_forall_reachable.mpr ⟨hconn.nonempty, fun {u v} hu hv ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hconn.reachable hu hv).exists_isPath
  exact (p.transfer (delLoops_le J) (walk_isPath_delLoops_edges p hp)).reachable hu

private lemma delLoops_bridgeless {J : Graph α β} (hbr : ∀ e, ¬ J.IsBridge e) :
    ∀ e, ¬ (delLoops J).IsBridge e := by
  intro e he
  obtain ⟨S, hSV, hcut⟩ := he.isEdgeCut_singleton.exists_edgeCut
  have hJcut : J.edgeCut S = {e} := by
    rw [← hcut]; ext f; simp only [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨x, y, hl, hxS, hyS⟩
      have hnl : ¬ ∃ z, J.IsLoopAt f z := fun ⟨z, hz⟩ ↦ by
        rcases hl.eq_and_eq_or_eq_and_eq hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hyS hxS
      refine ⟨x, y, ?_, hxS, hyS⟩
      rw [delLoops, Graph.deleteEdges_isLink]
      exact ⟨hl, hnl⟩
    · rintro ⟨x, y, hl, hxS, hyS⟩
      rw [delLoops, Graph.deleteEdges_isLink] at hl
      exact ⟨x, y, hl.1, hxS, hyS⟩
  obtain ⟨x, y, hl, hxS, hyS⟩ := Graph.mem_edgeCut_iff.mp (hJcut ▸ mem_singleton e)
  exact hbr e (isBridge_of_edgeCut_eq_singleton hl hxS hyS hJcut)

private lemma delLoops_dist_eq {J : Graph α β} (hconn : J.Connected) {u v : α}
    (hu : u ∈ V(J)) (hv : v ∈ V(J)) : (delLoops J).dist u v = J.dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp, hlen⟩ := (hconn.reachable hu hv).exists_path_of_dist
    have hq := Graph.Walk.dist_le
      (p.transfer (delLoops_le J) (walk_isPath_delLoops_edges p hp)) hu
    simpa [hlen] using hq
  · rw [← Nat.cast_le (α := ℕ∞), (hconn.reachable hu hv).coe_dist_eq_edist,
      ((delLoops_connected hconn).reachable hu hv).coe_dist_eq_edist]
    exact Graph.edist_anti (delLoops_le J) (x := u) (y := v)

private def inlGraph (J₀ : Graph α β) : Graph (α ⊕ ℕ) (β ⊕ ℕ) where
  vertexSet := Sum.inl '' V(J₀)
  edgeSet := Sum.inl '' E(J₀)
  IsLink e x y := ∃ e₀ x₀ y₀, e = Sum.inl e₀ ∧ x = Sum.inl x₀ ∧ y = Sum.inl y₀ ∧ J₀.IsLink e₀ x₀ y₀
  isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨e₀, x₀, y₀, he, hx, hy, hl⟩ ↦
    ⟨e₀, y₀, x₀, he, hy, hx, hl.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e a b c d ⟨e₀, a₀, b₀, rfl, rfl, rfl, h1⟩ ⟨e₁, c₀, d₀, he, rfl, rfl, h2⟩
    cases Sum.inl.inj he
    exact (h1.eq_and_eq_or_eq_and_eq h2).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      obtain ⟨x₀, y₀, hl⟩ := J₀.exists_isLink_of_mem_edgeSet he₀
      exact ⟨Sum.inl x₀, Sum.inl y₀, e₀, x₀, y₀, rfl, rfl, rfl, hl⟩
    · rintro ⟨_, _, e₀, _, _, rfl, _, _, hl⟩
      exact ⟨e₀, hl.edge_mem, rfl⟩
  left_mem_of_isLink := by
    rintro _ _ _ ⟨e₀, x₀, y₀, _, rfl, _, hl⟩
    exact ⟨x₀, hl.left_mem, rfl⟩

private lemma inlGraph_isLink_inl {J₀ : Graph α β} {e : β} {u v : α} (h : J₀.IsLink e u v) :
    (inlGraph J₀).IsLink (Sum.inl e) (Sum.inl u) (Sum.inl v) :=
  ⟨e, u, v, rfl, rfl, rfl, h⟩

private def walkToInl {J₀ : Graph α β} :
    ∀ {u v : α}, J₀.Walk u v → (inlGraph J₀).Walk (Sum.inl u) (Sum.inl v)
  | _, _, .nil => .nil
  | _, _, .cons e h q => .cons (Sum.inl e) (inlGraph_isLink_inl h) (walkToInl q)

private lemma walkToInl_length {J₀ : Graph α β} {u v : α} (p : J₀.Walk u v) :
    (walkToInl p).length = p.length := by
  induction p with
  | nil => simp [walkToInl]
  | cons _ _ _ ih => simp [walkToInl, ih]

private noncomputable def walkFromInlAux {J₀ : Graph α β} (a₀ : α) :
    ∀ {u v : α ⊕ ℕ}, (inlGraph J₀).Walk u v →
      J₀.Walk (u.elim id fun _ ↦ a₀) (v.elim id fun _ ↦ a₀)
  | _, _, .nil => .nil
  | u, _, @Graph.Walk.cons _ _ _ _ w _ _ hl q =>
    let e₀ := hl.choose
    let x₀ := hl.choose_spec.choose
    let y₀ := hl.choose_spec.choose_spec.choose
    have hsp := hl.choose_spec.choose_spec.choose_spec
    have hx : u.elim id (fun _ ↦ a₀) = x₀ := by rw [hsp.2.1]; rfl
    have hy : w.elim id (fun _ ↦ a₀) = y₀ := by rw [hsp.2.2.1]; rfl
    .cons e₀ (hx ▸ hy ▸ hsp.2.2.2) (walkFromInlAux a₀ q)

private noncomputable def walkFromInl {J₀ : Graph α β} {u₀ v₀ : α}
    (p : (inlGraph J₀).Walk (Sum.inl u₀) (Sum.inl v₀)) : J₀.Walk u₀ v₀ :=
  walkFromInlAux u₀ p

private lemma walkFromInlAux_length {J₀ : Graph α β} (a₀ : α) {u v : α ⊕ ℕ}
    (p : (inlGraph J₀).Walk u v) : (walkFromInlAux a₀ p).length = p.length := by
  induction p with
  | nil => simp [walkFromInlAux]
  | cons _ _ _ ih => simp [walkFromInlAux, ih]

private lemma walkFromInl_length {J₀ : Graph α β} {u₀ v₀ : α}
    (p : (inlGraph J₀).Walk (Sum.inl u₀) (Sum.inl v₀)) :
    (walkFromInl p).length = p.length :=
  walkFromInlAux_length u₀ p

private noncomputable def armedOfLoopless {J₀ : Graph α β} [Finite V(J₀)] [Finite E(J₀)]
    (hlo : J₀.Loopless) (hconn : J₀.Connected) (hbr : ∀ e, ¬ J₀.IsBridge e)
    {z : α} (hz : z ∈ V(J₀)) : ArmedRootedGraph α β where
  graph := inlGraph J₀
  loopless := ⟨fun _ _ ⟨_, _, _, _, hx, hy, hl⟩ ↦
    hlo.not_isLoopAt _ _ (Sum.inl.inj (hx.symm.trans hy) ▸ hl)⟩
  finite_verts := (Set.Finite.image Sum.inl (Set.toFinite V(J₀))).to_subtype
  finite_edges := (Set.Finite.image Sum.inl (Set.toFinite E(J₀))).to_subtype
  connected := by
    refine Graph.connected_iff_forall_reachable.mpr ⟨⟨Sum.inl z, z, hz, rfl⟩, ?_⟩
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    obtain ⟨p, -⟩ := (hconn.reachable hu hv).exists_isPath
    exact (walkToInl p).reachable ⟨u, hu, rfl⟩
  bridgeless := by
    intro e hbe
    obtain ⟨S, hSV, hcut⟩ := hbe.isEdgeCut_singleton.exists_edgeCut
    have heI : e ∈ E(inlGraph J₀) := by
      have : e ∈ (inlGraph J₀).edgeCut S := by rw [hcut]; exact mem_singleton e
      exact (Graph.mem_edgeCut_iff.mp this).choose_spec.choose_spec.1.edge_mem
    obtain ⟨e₀, -, rfl⟩ := heI
    let S₀ : Set α := {x | Sum.inl x ∈ S}
    have hJcut : J₀.edgeCut S₀ = {e₀} := by
      ext f; simp only [Graph.mem_edgeCut_iff, mem_singleton_iff]
      constructor
      · rintro ⟨x, y, hl, hxS, hyS⟩
        have hmem : Sum.inl f ∈ (inlGraph J₀).edgeCut S :=
          Graph.mem_edgeCut_iff.mpr ⟨Sum.inl x, Sum.inl y, ⟨f, x, y, rfl, rfl, rfl, hl⟩, hxS, hyS⟩
        rw [hcut, mem_singleton_iff] at hmem
        exact Sum.inl.inj hmem
      · intro hf; rw [hf]
        have hmem : Sum.inl e₀ ∈ (inlGraph J₀).edgeCut S := hcut ▸ mem_singleton (Sum.inl e₀)
        obtain ⟨a, b, ⟨f₀, x₀, y₀, hf', rfl, rfl, hl⟩, haS, hbS⟩ := Graph.mem_edgeCut_iff.mp hmem
        cases Sum.inl.inj hf'
        exact ⟨x₀, y₀, hl, haS, hbS⟩
    obtain ⟨x, y, hl, hxS, hyS⟩ := Graph.mem_edgeCut_iff.mp (hJcut ▸ mem_singleton e₀)
    exact hbr e₀ (isBridge_of_edgeCut_eq_singleton hl hxS hyS hJcut)
  root := Sum.inl z
  root_mem := ⟨z, hz, rfl⟩
  armTargets := ∅
  armTargets_subset := empty_subset _
  armTargets_inl := fun _ h ↦ h.elim
  mainArm := fun _ h ↦ h.elim
  secArm := fun _ h ↦ h.elim
  mainArm_isPath := fun _ h ↦ h.elim
  secArm_isPath := fun _ h ↦ h.elim
  mainArm_length := fun _ h ↦ h.elim
  secArm_length := fun _ h ↦ h.elim
  mainArm_edges_inr := fun _ h ↦ h.elim
  secArm_edges_inr := fun _ h ↦ h.elim
  arms_disjoint_edges := fun _ h ↦ h.elim
  arms_internallyDisjoint := fun _ h ↦ h.elim
  arms_ne_disjoint_edges := fun _ h ↦ h.elim
  arms_ne_disjoint_support := fun _ h ↦ h.elim
  mainArm_interior := fun _ h ↦ h.elim
  secArm_interior := fun _ h ↦ h.elim
  ordVerts_inl := by rintro v ⟨x, -, rfl⟩ - -; exact ⟨x, rfl⟩
  ordEdges_inl := by rintro e ⟨e₀, -, rfl⟩ -; exact ⟨e₀, rfl⟩

private lemma armedOfLoopless_graph {J₀ : Graph α β} [Finite V(J₀)] [Finite E(J₀)]
    (hlo : J₀.Loopless) (hconn : J₀.Connected) (hbr : ∀ e, ¬ J₀.IsBridge e)
    {z : α} (hz : z ∈ V(J₀)) :
    (armedOfLoopless hlo hconn hbr hz).graph = inlGraph J₀ := rfl

private lemma armedOfLoopless_root {J₀ : Graph α β} [Finite V(J₀)] [Finite E(J₀)]
    (hlo : J₀.Loopless) (hconn : J₀.Connected) (hbr : ∀ e, ¬ J₀.IsBridge e)
    {z : α} (hz : z ∈ V(J₀)) :
    (armedOfLoopless hlo hconn hbr hz).root = Sum.inl z := rfl

private lemma inlGraph_dist_eq {J₀ : Graph α β} (hconn : J₀.Connected) {u v : α}
    (hu : u ∈ V(J₀)) (hv : v ∈ V(J₀)) :
    (inlGraph J₀).dist (Sum.inl u) (Sum.inl v) = J₀.dist u v := by
  apply le_antisymm
  · obtain ⟨p, -, hlen⟩ := (hconn.reachable hu hv).exists_path_of_dist
    have hq := Graph.Walk.dist_le (walkToInl p) ⟨u, hu, rfl⟩
    simpa [walkToInl_length, hlen] using hq
  · have huI : Sum.inl u ∈ V(inlGraph J₀) := ⟨u, hu, rfl⟩
    have hvI : Sum.inl v ∈ V(inlGraph J₀) := ⟨v, hv, rfl⟩
    have hconnI : (inlGraph J₀).Connected := by
      refine Graph.connected_iff_forall_reachable.mpr ⟨⟨Sum.inl u, huI⟩, ?_⟩
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      obtain ⟨p, -⟩ := (hconn.reachable ha hb).exists_isPath
      exact (walkToInl p).reachable ⟨a, ha, rfl⟩
    obtain ⟨p, -, hlen⟩ := (hconnI.reachable huI hvI).exists_path_of_dist
    have hq := Graph.Walk.dist_le (walkFromInl p) hu
    simpa [walkFromInl_length, hlen] using hq

private lemma walk_lift_orientationAux {J₀ J : Graph α β} (hJ : J₀ ≤ J)
    {oI : (inlGraph J₀).Orientation} {o : J.Orientation}
    (hagree : ∀ e, e ∈ E(J₀) → ∀ (he : e ∈ E(J)) (heI : Sum.inl e ∈ E(inlGraph J₀)) x y,
      (oI.tail ⟨Sum.inl e, heI⟩ : α ⊕ ℕ) = Sum.inl x →
      (oI.head ⟨Sum.inl e, heI⟩ : α ⊕ ℕ) = Sum.inl y →
      (o.tail ⟨e, he⟩ : α) = x ∧ (o.head ⟨e, he⟩ : α) = y)
    (a₀ : α) {u v : α ⊕ ℕ} (w : (inlGraph J₀).Walk u v) (hw : w.FollowsOrientation oI) :
    ((walkFromInlAux a₀ w).mapLe hJ).FollowsOrientation o := by
  induction w with
  | nil => simp [walkFromInlAux]
  | @cons u' z' _ e hl q ih =>
    have hfw := (Graph.Walk.followsOrientation_cons hl q).mp hw
    dsimp only [walkFromInlAux]
    set e₀ := hl.choose
    set x₀ := hl.choose_spec.choose
    set y₀ := hl.choose_spec.choose_spec.choose
    have hsp := hl.choose_spec.choose_spec.choose_spec
    have heI : Sum.inl e₀ ∈ E(inlGraph J₀) := hsp.1 ▸ hl.edge_mem
    have he_eq : (⟨Sum.inl e₀, heI⟩ : E(inlGraph J₀)) = ⟨e, hl.edge_mem⟩ := Subtype.ext hsp.1.symm
    have ht_eq : (oI.tail ⟨Sum.inl e₀, heI⟩ : α ⊕ ℕ) = Sum.inl x₀ := by
      rw [he_eq]; exact hfw.1.trans hsp.2.1
    have hh_eq : (oI.head ⟨Sum.inl e₀, heI⟩ : α ⊕ ℕ) = Sum.inl y₀ := by
      rw [he_eq]; exact hfw.2.1.trans hsp.2.2.1
    have hag := hagree e₀ hsp.2.2.2.edge_mem (hJ.edgeSet_mono hsp.2.2.2.edge_mem) heI x₀ y₀
      ht_eq hh_eq
    rw [Graph.Walk.mapLe_cons, Graph.Walk.followsOrientation_cons]
    refine ⟨?_, ?_, ih hfw.2.2⟩
    · have hux : u'.elim id (fun _ ↦ a₀) = x₀ := by rw [hsp.2.1]; rfl
      exact hag.1.trans hux.symm
    · have hzy : z'.elim id (fun _ ↦ a₀) = y₀ := by rw [hsp.2.2.1]; rfl
      exact hag.2.trans hzy.symm

private lemma walk_lift_orientation {J₀ J : Graph α β} (hJ : J₀ ≤ J)
    {oI : (inlGraph J₀).Orientation} {o : J.Orientation}
    (hagree : ∀ e, e ∈ E(J₀) → ∀ (he : e ∈ E(J)) (heI : Sum.inl e ∈ E(inlGraph J₀)) x y,
      (oI.tail ⟨Sum.inl e, heI⟩ : α ⊕ ℕ) = Sum.inl x →
      (oI.head ⟨Sum.inl e, heI⟩ : α ⊕ ℕ) = Sum.inl y →
      (o.tail ⟨e, he⟩ : α) = x ∧ (o.head ⟨e, he⟩ : α) = y)
    {u v : α} (w : (inlGraph J₀).Walk (Sum.inl u) (Sum.inl v))
    (hw : w.FollowsOrientation oI) :
    ((walkFromInl w).mapLe hJ).FollowsOrientation o :=
  walk_lift_orientationAux hJ hagree u w hw

private lemma isStronglyConnected_transport {γ δ : Type*} {G₁ G₂ : Graph γ δ} (h : G₁ = G₂)
    {o : G₁.Orientation} (ho : @Quiver.IsStronglyConnected V(G₁) ⟨o.Hom⟩) :
    @Quiver.IsStronglyConnected V(G₂) ⟨(h ▸ o).Hom⟩ := by
  subst h; exact ho

private lemma followsOrientation_transport {γ δ : Type*} {G₁ G₂ : Graph γ δ} (h : G₁ = G₂)
    {o : G₁.Orientation} {a a' b b' : γ} (ha : a = a') (hb : b = b') {w : G₁.Walk a b}
    (hw : w.FollowsOrientation o) :
    ((w.copy ha hb).mapLe h.le).FollowsOrientation (h ▸ o) := by
  subst h ha hb; simpa using hw

/-- Theorem 3.2: Every finite connected bridgeless multigraph `J` with
`J.dist z x ≤ R` for all `x ∈ V(J)` has a strong orientation in which both directed distances
between `z` and every vertex `x` are at most `R * (R + 1)`. -/
theorem thm_radius (J : Graph α β) [Finite V(J)] [Finite E(J)]
    (hconn : J.Connected) (hbridge : ∀ e, ¬ J.IsBridge e) {z : α} (hz : z ∈ V(J)) (R : ℕ)
    (hR : ∀ x ∈ V(J), J.dist z x ≤ R) :
    ∃ o : J.Orientation, @Quiver.IsStronglyConnected V(J) ⟨o.Hom⟩ ∧
      ∀ x : V(J), o.dist ⟨z, hz⟩ x ≤ R * (R + 1) ∧ o.dist x ⟨z, hz⟩ ≤ R * (R + 1) := by
  classical
  let J₀ := delLoops J
  have hJ₀_le : J₀ ≤ J := delLoops_le J
  have hconn₀ : J₀.Connected := delLoops_connected hconn
  have hbr₀ : ∀ e, ¬ J₀.IsBridge e := delLoops_bridgeless hbridge
  have hz₀ : z ∈ V(J₀) := hz
  have : Finite V(J₀) := Set.Finite.subset (Set.toFinite V(J)) hJ₀_le.vertexSet_mono
  have : Finite E(J₀) := Set.Finite.subset (Set.toFinite E(J)) hJ₀_le.edgeSet_mono
  let A := armedOfLoopless (delLoops_loopless J) hconn₀ hbr₀ hz₀
  have hAgr : A.graph = inlGraph J₀ := armedOfLoopless_graph ..
  have hAroot : A.root = Sum.inl z := armedOfLoopless_root ..
  let oA₀ : (inlGraph J₀).Orientation := hAgr ▸ rootedOrient true A
  have hdflt := Graph.Orientation.ofEdgeEnds J
  let oHead : E(J) → V(J) := fun e ↦
    if he₀ : e.1 ∈ E(J₀) then
      ⟨(oA₀.head ⟨Sum.inl e.1, e.1, he₀, rfl⟩).2.choose,
        hJ₀_le.vertexSet_mono (oA₀.head ⟨Sum.inl e.1, e.1, he₀, rfl⟩).2.choose_spec.1⟩
    else hdflt.head e
  have hhead_inc : ∀ e : E(J), J.Inc e.1 (oHead e) := fun e ↦ by
    dsimp only [oHead]; split_ifs with he₀
    · have hlA := oA₀.isLink ⟨Sum.inl e.1, e.1, he₀, rfl⟩
      rcases hlA with ⟨e', x₀, y₀, he', hx, hy, hl₀⟩
      cases Sum.inl.inj he'
      have hch := (oA₀.head ⟨Sum.inl e.1, e.1, he₀, rfl⟩).2.choose_spec.2
      have hy_eq : (oA₀.head ⟨Sum.inl e.1, e.1, he₀, rfl⟩).2.choose = y₀ :=
        Sum.inl.inj (hch.trans hy)
      dsimp only
      rw [hy_eq]
      exact (hl₀.mono hJ₀_le).symm.inc_left
    · exact hdflt.head_inc e
  let o : J.Orientation := Graph.Orientation.ofHead oHead hhead_inc
  have hagree : ∀ e, e ∈ E(J₀) → ∀ (he : e ∈ E(J)) (heI : Sum.inl e ∈ E(inlGraph J₀)) x y,
      (oA₀.tail ⟨Sum.inl e, heI⟩ : α ⊕ ℕ) = Sum.inl x →
      (oA₀.head ⟨Sum.inl e, heI⟩ : α ⊕ ℕ) = Sum.inl y →
      (o.tail ⟨e, he⟩ : α) = x ∧ (o.head ⟨e, he⟩ : α) = y := by
    intro e he₀ he heI x y ht hh
    have hlinkA := oA₀.isLink ⟨Sum.inl e, heI⟩
    rcases hlinkA with ⟨e', x', y', he', htx, hhy, hl₀⟩
    cases Sum.inl.inj he'
    have hhy' : y = y' := Sum.inl.inj (hh.symm.trans hhy)
    have htx' : x = x' := Sum.inl.inj (ht.symm.trans htx)
    subst hhy' htx'
    have hhead : (o.head ⟨e, he⟩ : α) = y := by
      simp only [o, Graph.Orientation.ofHead_head]
      dsimp only [oHead]
      split_ifs
      exact Sum.inl.inj ((oA₀.head ⟨Sum.inl e, e, he₀, rfl⟩).2.choose_spec.2.trans hh)
    refine ⟨?_, hhead⟩
    have hl := o.isLink ⟨e, he⟩; rw [hhead] at hl
    exact hl.left_unique (hl₀.mono hJ₀_le)
  have hR_A : A.graph.ecc A.root ≤ R := by
    have : Finite V(A.graph) := A.finite_verts
    refine (A.connected.ecc_le_iff A.root_mem).mpr ?_
    rw [hAgr, hAroot]
    rintro _ ⟨x, hx, rfl⟩
    rw [inlGraph_dist_eq hconn₀ hz₀ hx, delLoops_dist_eq hconn hz hx]
    exact hR x hx
  have hscA₀ : @Quiver.IsStronglyConnected V(inlGraph J₀) ⟨oA₀.Hom⟩ :=
    isStronglyConnected_transport hAgr (rootedOrient_isStronglyConnected true A)
  have hsc : @Quiver.IsStronglyConnected V(J) ⟨o.Hom⟩ := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
    obtain ⟨pA⟩ := hscA₀ ⟨Sum.inl u, u, hu, rfl⟩ ⟨Sum.inl v, v, hv, rfl⟩
    obtain ⟨w, -, -⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp
      (Graph.Orientation.edist_le_length pA)
    have hw_fo := walk_lift_orientation hJ₀_le hagree (oA₀.forgetWalk w)
      (oA₀.followsOrientation_forgetWalk w)
    exact (Graph.Orientation.nonempty_arrowWalk_iff o ⟨u, hu⟩ ⟨v, hv⟩).mpr ⟨_, hw_fo⟩
  refine ⟨o, hsc, fun ⟨x, hx⟩ ↦ ?_⟩
  by_cases hxz : x = z
  · subst hxz; simp
  · have hx_ord : Sum.inl x ∈ A.ordVerts :=
      (A.mem_ordVerts_inl_iff x).mpr ⟨hAgr ▸ ⟨x, hx, rfl⟩,
        fun h ↦ hxz (Sum.inl.inj (hAroot ▸ h))⟩
    obtain ⟨⟨p, -, hp_fo, hp_len, -⟩, ⟨q, hq_c, hq_len, -⟩⟩ :=
      rootedOrient_spec true A hR_A hx_ord
    have hqd := (candValid_def A (rootedOrient true A) R 0 (Sum.inl x) q).mp hq_c
    have hdist : A.graph.dist A.root (Sum.inl x) ≤ R := by
      rw [hAgr, hAroot, inlGraph_dist_eq hconn₀ hz₀ hx, delLoops_dist_eq hconn hz hx]
      exact hR x hx
    have hp_A : p.length ≤ R * (R + 1) :=
      hp_len.trans (boundC_le_boundA hdist)
    have hq_A : q.length ≤ R * (R + 1) :=
      hq_len.trans (boundC_le_boundA hdist)
    let pI : (inlGraph J₀).Walk (Sum.inl z) (Sum.inl x) := (p.copy hAroot rfl).mapLe hAgr.le
    let qI : (inlGraph J₀).Walk (Sum.inl x) (Sum.inl z) := (q.copy rfl hAroot).mapLe hAgr.le
    have hpI_fo : pI.FollowsOrientation oA₀ :=
      followsOrientation_transport hAgr hAroot rfl hp_fo
    have hqI_fo : qI.FollowsOrientation oA₀ :=
      followsOrientation_transport hAgr rfl hAroot hqd.2.1
    have hp_walk := walk_lift_orientation hJ₀_le hagree pI hpI_fo
    have hq_walk := walk_lift_orientation hJ₀_le hagree qI hqI_fo
    have hp_d := o.dist_le_length_of_isStronglyConnected hsc
      (((walkFromInl pI).mapLe hJ₀_le).toOriented hp_walk hz)
    have hq_d := o.dist_le_length_of_isStronglyConnected hsc
      (((walkFromInl qI).mapLe hJ₀_le).toOriented hq_walk hx)
    simp only [Graph.Walk.length_toOriented, Graph.Walk.length_mapLe,
      walkFromInl_length, pI, qI, Graph.Walk.length_copy] at hp_d hq_d
    exact ⟨hp_d.trans hp_A, hq_d.trans hq_A⟩

end RadiusTheorem

section EdgeCoverLemma
variable {V : Type*}

private lemma isEdgeConnected_two_of_connected_bridgeless (G : SimpleGraph V) (hG : G.Connected)
    (hbr : ∀ e, ¬ G.IsBridge e) : G.IsEdgeConnected 2 := by
  have : G.Preconnected := hG.preconnected
  exact SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mpr hbr

private lemma exists_min_walk_avoiding_edge {G : SimpleGraph V} (hG : G.Connected) {u v w : V}
    (hadj : G.Adj u v) {R : ℕ} (hcov : min (G.dist u w) (G.dist v w) ≤ R) :
    ∃ a : V, (a = u ∨ a = v) ∧ ∃ W : (G.deleteEdges {s(u, v)}).Walk a w, W.length ≤ R := by
  classical
  by_cases hle : G.dist u w ≤ G.dist v w
  · obtain ⟨W, hWlen⟩ := (hG u w).exists_walk_length_eq_dist
    have hnot : s(u, v) ∉ W.edges := fun hm ↦ by
      have hv : v ∈ W.support := W.snd_mem_support_of_mem_edges hm
      have hne : u ≠ v := hadj.ne
      have htake_pos : 0 < (W.takeUntil v hv).length := by
        cases ht : W.takeUntil v hv with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp
      have hlen_sum := congrArg SimpleGraph.Walk.length (W.take_spec hv)
      simp only [SimpleGraph.Walk.length_append] at hlen_sum
      have hdv : G.dist v w ≤ (W.dropUntil v hv).length := SimpleGraph.dist_le (W.dropUntil v hv)
      omega
    refine ⟨u, Or.inl rfl, W.toDeleteEdges {s(u, v)} fun e he he_mem ↦
      hnot (by simpa using (mem_singleton_iff.mp he_mem) ▸ he), ?_⟩
    have : G.dist u w ≤ R := by omega
    simpa [hWlen]
  · push Not at hle
    obtain ⟨W, hWlen⟩ := (hG v w).exists_walk_length_eq_dist
    have hnot : s(u, v) ∉ W.edges := fun hm ↦ by
      have hu : u ∈ W.support := W.fst_mem_support_of_mem_edges hm
      have hne : v ≠ u := hadj.ne.symm
      have htake_pos : 0 < (W.takeUntil u hu).length := by
        cases ht : W.takeUntil u hu with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp
      have hlen_sum := congrArg SimpleGraph.Walk.length (W.take_spec hu)
      simp only [SimpleGraph.Walk.length_append] at hlen_sum
      have hdu : G.dist u w ≤ (W.dropUntil u hu).length := SimpleGraph.dist_le (W.dropUntil u hu)
      omega
    refine ⟨v, Or.inr rfl, W.toDeleteEdges {s(u, v)} fun e he he_mem ↦
      hnot (by simpa using (mem_singleton_iff.mp he_mem) ▸ he), ?_⟩
    have : G.dist v w ≤ R := by omega
    simpa [hWlen]

private def cycleContractGraph (G : SimpleGraph V) (S : Set V) [DecidablePred (· ∈ S)] :
    Graph (Option V) (Sym2 V) where
  vertexSet := insert none {x : Option V | ∃ y ∉ S, x = some y}
  edgeSet := {e : Sym2 V | e ∈ E(Graph.ofSimpleGraph G) ∧ ∃ z ∉ S, z ∈ e}
  IsLink e a b := e ∈ E(Graph.ofSimpleGraph G) ∧ (∃ z ∉ S, z ∈ e) ∧
    ∃ x y : V, G.Adj x y ∧ e = s(x, y) ∧
      a = (if x ∈ S then none else some x) ∧ b = (if y ∈ S then none else some y)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨heG, hz, x, y, hadj, heq, ha, hb⟩ ↦
    ⟨heG, hz, y, x, hadj.symm, heq.trans Sym2.eq_swap, hb, ha⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e a b c d ⟨_, _, x, y, _, he1, rfl, rfl⟩ ⟨_, _, x', y', _, he2, rfl, rfl⟩
    rcases Sym2.eq_iff.mp (he1.symm.trans he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨heG, hz⟩
      obtain ⟨x, y, hl⟩ := (Graph.ofSimpleGraph G).exists_isLink_of_mem_edgeSet heG
      rw [Graph.ofSimpleGraph_isLink] at hl
      exact ⟨_, _, heG, hz, x, y, G.mem_edgeSet.mp (hl.1 ▸ hl.2), hl.1, rfl, rfl⟩
    · rintro ⟨_, _, heG, hz, -⟩; exact ⟨heG, hz⟩
  left_mem_of_isLink := by
    rintro _ _ _ ⟨_, _, x, -, -, -, rfl, -⟩
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx]

private lemma cycleContract_connected {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) {S : Set V} [DecidablePred (· ∈ S)] (huS : u ∈ S) (hvS : v ∈ S)
    {R : ℕ} (hcov : ∀ x, min (G.dist u x) (G.dist v x) ≤ R) :
    (cycleContractGraph G S).Connected ∧
      ∀ w ∈ V(cycleContractGraph G S), (cycleContractGraph G S).dist none w ≤ R := by
  classical
  have lift_out : ∀ {b x : V} (q : G.Walk b x), (∀ w ∈ q.support, w ∉ S) →
      ∃ qC : (cycleContractGraph G S).Walk (some b) (some x), qC.length = q.length := by
    intro b x q hno
    induction q with
    | nil => exact ⟨.nil, by simp⟩
    | @cons b c x hbc r' ih' =>
      have hbS : b ∉ S := hno b (by simp)
      have hcS : c ∉ S := hno c (by simp)
      obtain ⟨qC, hql⟩ := ih' fun w hw ↦ hno w (by simp [hw])
      have hlink : (cycleContractGraph G S).IsLink s(b, c) (some b) (some c) :=
        ⟨G.mem_edgeSet.mpr hbc, ⟨b, hbS, by simp⟩, b, c, hbc, rfl,
          (by simp [hbS]), (by simp [hcS])⟩
      exact ⟨.cons s(b, c) hlink qC, by simp [hql]⟩
  have reach_len : ∀ n (x : V), x ∉ S → ∀ {y : V} (p : G.Walk y x), p.length = n → y ∈ S →
      ∃ q : (cycleContractGraph G S).Walk none (some x), q.length ≤ p.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxS y p hlen hyS
      cases p with
      | nil => exact (hxS hyS).elim
      | @cons y z x hyz r =>
        rw [SimpleGraph.Walk.length_cons] at hlen
        by_cases hzS : z ∈ S
        · obtain ⟨q, hq⟩ := ih r.length (by omega) x hxS r rfl hzS
          exact ⟨q, hq.trans (by simp)⟩
        · by_cases hall : ∀ w ∈ r.support, w ∉ S
          · obtain ⟨qC, hql⟩ := lift_out r hall
            have hlink : (cycleContractGraph G S).IsLink s(y, z) none (some z) :=
              ⟨G.mem_edgeSet.mpr hyz, ⟨z, hzS, by simp⟩, y, z, hyz, rfl,
                (by simp [hyS]), (by simp [hzS])⟩
            exact ⟨.cons s(y, z) hlink qC, by simp [hql]⟩
          · push Not at hall
            obtain ⟨w, hwr, hwS⟩ := hall
            let hr_drop := r.dropUntil w hwr
            have hdr_len : hr_drop.length ≤ r.length := r.length_dropUntil_le_length hwr
            obtain ⟨q, hq⟩ := ih hr_drop.length (by omega) x hxS hr_drop rfl hwS
            exact ⟨q, hq.trans (hdr_len.trans (by simp))⟩
  have reach_of : ∀ x ∉ S, ∃ p : (cycleContractGraph G S).Walk none (some x), p.length ≤ R := by
    intro x hxS
    obtain ⟨a, ha, W, hWlen⟩ := exists_min_walk_avoiding_edge hG hadj (hcov x)
    let W' : G.Walk a x := W.mapLe (G.deleteEdges_le _)
    have haS : a ∈ S := ha.elim (· ▸ huS) (· ▸ hvS)
    obtain ⟨q, hq⟩ := reach_len W'.length x hxS W' rfl haS
    exact ⟨q, hq.trans (by simpa [W'] using hWlen)⟩
  refine ⟨Graph.connected_iff_forall_reachable.mpr ⟨⟨none, Or.inl rfl⟩, fun {a b} ha hb ↦ ?_⟩,
      fun w hw ↦ ?_⟩
  · have to_none : ∀ x ∈ V(cycleContractGraph G S),
        (cycleContractGraph G S).Reachable x none := by
      rintro _ (rfl | ⟨y, hyS, rfl⟩)
      · exact Graph.Reachable.refl (Or.inl rfl)
      · obtain ⟨q, -⟩ := reach_of y hyS
        exact (q.reachable (Or.inl rfl)).symm
    exact (to_none a ha).trans (to_none b hb).symm
  · rcases hw with rfl | ⟨y, hyS, rfl⟩
    · simp
    · obtain ⟨q, hql⟩ := reach_of y hyS
      exact (Graph.Walk.dist_le q (Or.inl rfl)).trans hql

private lemma cycleContract_bridgeless {G : SimpleGraph V} (hbr : ∀ e, ¬ G.IsBridge e)
    (S : Set V) [DecidablePred (· ∈ S)] : ∀ e, ¬ (cycleContractGraph G S).IsBridge e := by
  classical
  intro e hbe
  obtain ⟨T₀, hT₀V, hcut₀⟩ := hbe.isEdgeCut_singleton.exists_edgeCut
  obtain ⟨T, hTV, hcut, hnone⟩ :
      ∃ T ⊆ V(cycleContractGraph G S),
        (cycleContractGraph G S).edgeCut T = {e} ∧ none ∉ T :=
    if hnt : none ∈ T₀ then
      ⟨V(cycleContractGraph G S) \ T₀, sdiff_subset,
        by rw [Graph.edgeCut_vertexSet_diff, hcut₀], fun h ↦ h.2 hnt⟩
    else ⟨T₀, hT₀V, hcut₀, hnt⟩
  let TG : Set V := {y | some y ∈ T}
  have hTG_sub : ∀ y ∈ TG, y ∉ S := fun y hy hyS ↦ by
    rcases hTV hy with h | ⟨y', hy', heq⟩
    · cases h
    · cases Option.some.inj heq; exact hy' hyS
  have hcutG : (Graph.ofSimpleGraph G).edgeCut TG = {e} := by
    ext f; simp only [Graph.mem_edgeCut_iff, mem_singleton_iff]
    constructor
    · rintro ⟨a, b, hl, ha, hb⟩
      rw [Graph.ofSimpleGraph_isLink] at hl
      have hadj : G.Adj a b := G.mem_edgeSet.mp (hl.1 ▸ hl.2)
      have haS : a ∉ S := hTG_sub a ha
      have hfa : (if a ∈ S then none else some a) = some a :=
        ite_eq_right_iff.mpr fun h ↦ (haS h).elim
      have hfb_not : (if b ∈ S then none else some b) ∉ T := by
        split_ifs with hbS
        · exact hnone
        · exact hb
      have hmem : f ∈ (cycleContractGraph G S).edgeCut T := Graph.mem_edgeCut_iff.mpr
        ⟨some a, if b ∈ S then none else some b,
          ⟨hl.1 ▸ hl.2, ⟨a, haS, by simp [hl.1]⟩, a, b, hadj, hl.1, hfa.symm, rfl⟩,
          ha, hfb_not⟩
      rwa [hcut, mem_singleton_iff] at hmem
    · intro hfe; subst hfe
      have hmem : f ∈ (cycleContractGraph G S).edgeCut T := hcut ▸ mem_singleton f
      obtain ⟨c, d, ⟨heG, -, x, y, hadj, rfl, rfl, rfl⟩, hc, hd⟩ := Graph.mem_edgeCut_iff.mp hmem
      have hxS : x ∉ S := fun hx ↦ hnone (by simpa [hx] using hc)
      have hxT : x ∈ TG := by simpa [TG, hxS] using hc
      have hyT : y ∉ TG := fun hy ↦ by
        have hyS := hTG_sub y hy
        have hfy : (if y ∈ S then none else some y) = some y :=
          ite_eq_right_iff.mpr fun h ↦ (hyS h).elim
        exact hd (hfy.symm ▸ hy)
      exact ⟨x, y, by simp [Graph.ofSimpleGraph_isLink, hadj], hxT, hyT⟩
  obtain ⟨x, y, hl, hx, hy⟩ := Graph.mem_edgeCut_iff.mp (hcutG ▸ mem_singleton e)
  rw [Graph.ofSimpleGraph_isLink] at hl
  have hnot_reach : ¬ (G.deleteEdges {e}).Reachable x y := fun ⟨w⟩ ↦ by
    have hwalk : ∀ {a b : V} (p : (G.deleteEdges {e}).Walk a b), a ∈ TG → b ∉ TG → False := by
      intro a b p ha hb
      induction p with
      | nil => exact hb ha
      | @cons a c b hac r ih =>
        by_cases hc : c ∈ TG
        · exact ih hc hb
        · obtain ⟨hadj_G, hne_e⟩ := SimpleGraph.deleteEdges_adj.mp hac
          have hmem : s(a, c) ∈ (Graph.ofSimpleGraph G).edgeCut TG := Graph.mem_edgeCut_iff.mpr
            ⟨a, c, by simp [Graph.ofSimpleGraph_isLink, hadj_G], ha, hc⟩
          rw [hcutG, mem_singleton_iff] at hmem
          exact hne_e (mem_singleton_iff.mpr hmem)
    exact hwalk w hx hy
  have hbr_xy : G.IsBridge s(x, y) := SimpleGraph.isBridge_iff.mpr (hl.1 ▸ hnot_reach)
  exact hbr e (hl.1 ▸ hbr_xy)

private lemma walk_getVert_idx_of_isPath {G : SimpleGraph V} [DecidableEq V] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).length = i := by
  rw [SimpleGraph.Walk.length_takeUntil]
  have hlt : i < p.support.length := by rw [p.length_support]; omega
  rw [← p.support_getElem_eq_getVert hlt]
  exact hp.support_nodup.idxOf_getElem i hlt

private lemma walk_idxOf_getVert_of_isPath {G : SimpleGraph V} [DecidableEq V] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    p.support.idxOf (p.getVert i) = i := by
  have hlen : i < p.support.length := by rw [p.length_support]; omega
  rw [← p.support_getElem_eq_getVert hlen]
  exact hp.support_nodup.idxOf_getElem i hlen

private lemma cycleContract_lift_to_none {G : SimpleGraph V} {S : Set V} [DecidablePred (· ∈ S)]
    {oJ : (cycleContractGraph G S).Orientation} {oG : (Graph.ofSimpleGraph G).Orientation}
    (hagree : ∀ e (heJ : e ∈ E(cycleContractGraph G S)) (heG : e ∈ E(Graph.ofSimpleGraph G))
      (x y : V), G.Adj x y → e = s(x, y) →
      (oJ.tail ⟨e, heJ⟩).1 = (if x ∈ S then none else some x) →
      (oJ.head ⟨e, heJ⟩).1 = (if y ∈ S then none else some y) →
      (oG.tail ⟨e, heG⟩ : V) = x ∧ (oG.head ⟨e, heG⟩ : V) = y)
    {x : V} (hxS : x ∉ S) (w : (cycleContractGraph G S).Walk (some x) none)
    (hw_p : w.IsPath) (hw_fo : w.FollowsOrientation oJ) :
    ∃ c ∈ S, ∃ wG : (Graph.ofSimpleGraph G).Walk x c,
      wG.FollowsOrientation oG ∧ wG.length = w.length := by
  suffices h : ∀ {u v : Option V} (w : (cycleContractGraph G S).Walk u v),
      w.IsPath → w.FollowsOrientation oJ →
      ∀ {x : V}, u = some x → v = none → x ∉ S →
      ∃ c ∈ S, ∃ wG : (Graph.ofSimpleGraph G).Walk x c,
        wG.FollowsOrientation oG ∧ wG.length = w.length from
    h w hw_p hw_fo rfl rfl hxS
  intro u v w hw_p hw_fo
  induction w with
  | nil => intro x hu hv _; cases (hu.symm.trans hv)
  | @cons a b c e hl q ih =>
    intro x hu hv hxS
    subst hu hv
    have hfw := (Graph.Walk.followsOrientation_cons hl q).mp hw_fo
    have hfw_t := hfw.1
    have hfw_h := hfw.2.1
    have hfw_q := hfw.2.2
    have hlen_w : (Graph.Walk.cons e hl q).length = q.length + 1 := Graph.Walk.length_cons _ _ _
    have hnd := hw_p.support_nodup
    rw [Graph.Walk.support_cons, List.nodup_cons] at hnd
    have hq_p : q.IsPath := (Graph.Walk.isPath_def _).mpr hnd.2
    have h_edge : e ∈ E(cycleContractGraph G S) := hl.edge_mem
    obtain ⟨x₀, y₀, hadj, heq, ha_eq, hb_eq⟩ := hl.2.2
    have hx_eq : x₀ = x := by
      by_cases h0 : x₀ ∈ S
      · simp [h0] at ha_eq
      · exact (Option.some.inj (by simpa [h0] using ha_eq)).symm
    subst hx_eq
    have he_eq : (⟨s(x₀, y₀), heq ▸ h_edge⟩ : E(cycleContractGraph G S)) = ⟨e, h_edge⟩ :=
      Subtype.ext heq.symm
    have ht1 : (oJ.tail ⟨s(x₀, y₀), heq ▸ h_edge⟩).1 = (if x₀ ∈ S then none else some x₀) := by
      rw [he_eq]; exact hfw_t.trans ha_eq
    have hh1 : (oJ.head ⟨s(x₀, y₀), heq ▸ h_edge⟩).1 = (if y₀ ∈ S then none else some y₀) := by
      rw [he_eq]; exact hfw_h.trans hb_eq
    have hag := hagree s(x₀, y₀) (heq ▸ h_edge) (G.mem_edgeSet.mpr hadj) x₀ y₀ hadj rfl ht1 hh1
    have hlG : (Graph.ofSimpleGraph G).IsLink s(x₀, y₀) x₀ y₀ := by
      simp [Graph.ofSimpleGraph_isLink, hadj]
    have hstep : hlG.toWalk.FollowsOrientation oG :=
      (Graph.IsLink.followsOrientation_toWalk_iff hlG).mpr hag
    cases b with
    | none =>
      have hyS : y₀ ∈ S := by
        by_contra hyn
        simp [hyn] at hb_eq
      have hq_nil : q = .nil := by
        cases q with
        | nil => rfl
        | cons _ _ q' =>
          have hnd2 := hq_p.support_nodup
          rw [Graph.Walk.support_cons, List.nodup_cons] at hnd2
          exact (hnd2.1 q'.end_mem_support).elim
      subst hq_nil
      exact ⟨y₀, hyS, hlG.toWalk, hstep, by
        rw [Graph.IsLink.length_toWalk, hlen_w, Graph.Walk.length_nil]⟩
    | some z =>
      have hzS : z ∉ S := by
        by_cases h0 : y₀ ∈ S
        · simp [h0] at hb_eq
        · have hyz' : some z = some y₀ := by simpa [h0] using hb_eq
          exact fun h ↦ by cases Option.some.inj hyz'; exact h0 h
      have hyz : y₀ = z := by
        by_cases h0 : y₀ ∈ S
        · simp [h0] at hb_eq
        · exact (Option.some.inj (by simpa [h0] using hb_eq)).symm
      subst hyz
      obtain ⟨c, hcS, wG, hwG_fo, hwG_len⟩ := ih hq_p hfw_q rfl rfl hzS
      exact ⟨c, hcS, .cons s(x₀, y₀) hlG wG,
        (Graph.Walk.followsOrientation_cons hlG wG).mpr ⟨hag.1, hag.2, hwG_fo⟩,
        by rw [Graph.Walk.length_cons, hlen_w, hwG_len]⟩

/-- Lemma 2.5, orientation form: if an edge `uv` of a finite connected
bridgeless simple graph `G` has covering radius at most `R`, then `Graph.ofSimpleGraph G` admits a
strongly connected orientation of diameter at most `2 * R ^ 2 + 4 * R + 1`. -/
theorem lem_edge_cover_orientation [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) {u v : V} (hadj : G.Adj u v) {R : ℕ}
    (hcov : edgeCoverRadius G u v ≤ R) :
    ∃ o : (Graph.ofSimpleGraph G).Orientation,
      @Quiver.IsStronglyConnected V(Graph.ofSimpleGraph G) ⟨o.Hom⟩ ∧
      o.diam ≤ 2 * R ^ 2 + 4 * R + 1 := by
  classical
  have : Nonempty V := hG.nonempty
  have hcov' : ∀ x, min (G.dist u x) (G.dist v x) ≤ R := edgeCoverRadius_le_iff.mp hcov
  have hdel_reach : (G.deleteEdges {s(u, v)}).Reachable u v :=
    not_not.mp (SimpleGraph.isBridge_iff.not.mp (hbridge s(u, v)))
  obtain ⟨P', hP'_len⟩ := hdel_reach.exists_walk_length_eq_dist
  have hP'_p : P'.IsPath := P'.isPath_of_length_eq_dist hP'_len
  let P : G.Walk u v := P'.mapLe (G.deleteEdges_le _)
  have hP_p : P.IsPath := hP'_p.mapLe _
  have hP_len_eq : P.length = P'.length := by simp [P]
  have hP_not_uv : s(u, v) ∉ P.edges := fun hm ↦ by
    rw [show P.edges = P'.edges by simp [P]] at hm
    have hm' := P'.edges_subset_edgeSet hm
    rw [SimpleGraph.edgeSet_deleteEdges] at hm'
    exact hm'.2 rfl
  have hP_min_cov : ∀ i ≤ P.length, min i (P.length - i) ≤ R := by
    intro i hi
    set w := P.getVert i
    have hw_mem : w ∈ P'.support := by
      have hwP : w ∈ P.support := P.getVert_mem_support i
      simpa [P] using hwP
    have htake : (P'.takeUntil w hw_mem).length = i := by
      have hge : w = P'.getVert i := by simp [w, P]
      have hi' : i ≤ P'.length := hP_len_eq ▸ hi
      rw [SimpleGraph.Walk.length_takeUntil, hge]
      exact walk_idxOf_getVert_of_isPath hP'_p hi'
    have hsum := congrArg SimpleGraph.Walk.length (P'.take_spec hw_mem)
    simp only [SimpleGraph.Walk.length_append, htake] at hsum
    obtain ⟨a, ha, W, hWlen⟩ := exists_min_walk_avoiding_edge hG hadj (hcov' w)
    rcases ha with h_eq | h_eq
    · let W₁ := W.copy h_eq rfl
      have hW₁ : W₁.length ≤ R := by simpa [W₁] using hWlen
      have hle := (G.deleteEdges {s(u, v)}).dist_le (W₁.append (P'.dropUntil w hw_mem))
      rw [SimpleGraph.Walk.length_append, ← hP'_len] at hle
      omega
    · let W₁ := W.copy h_eq rfl
      have hW₁ : W₁.length ≤ R := by simpa [W₁] using hWlen
      have hle := (G.deleteEdges {s(u, v)}).dist_le ((P'.takeUntil w hw_mem).append W₁.reverse)
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, htake, ← hP'_len] at hle
      omega
  have hP_le : P.length ≤ 2 * R + 1 := by
    have := hP_min_cov (P.length / 2) (Nat.div_le_self _ _)
    omega
  let S : Set V := {x | x ∈ P.support}
  have huS : u ∈ S := P.start_mem_support
  have hvS : v ∈ S := P.end_mem_support
  let J := cycleContractGraph G S
  have hconnJ : J.Connected ∧ ∀ w ∈ V(J), J.dist none w ≤ R :=
    cycleContract_connected hG hadj huS hvS hcov'
  have hbrJ : ∀ e, ¬ J.IsBridge e := cycleContract_bridgeless hbridge S
  have : Finite V(J) := by
    refine Set.Finite.insert _ (Set.Finite.subset (Set.toFinite (Set.range some)) ?_)
    rintro _ ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
  have : Finite E(J) := Set.Finite.subset (Set.toFinite E(Graph.ofSimpleGraph G)) fun _ h ↦ h.1
  obtain ⟨oJ, hoJ_sc, hoJ_dist⟩ :=
    thm_radius J hconnJ.1 hbrJ (Or.inl rfl) R hconnJ.2
  let dflt := Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)
  let oHead : E(Graph.ofSimpleGraph G) → V(Graph.ofSimpleGraph G) := fun e ↦
    if heJ : e.1 ∈ E(J) then
      match (oJ.head ⟨e.1, heJ⟩).1 with
      | some y => ⟨y, trivial⟩
      | none =>
        match (oJ.tail ⟨e.1, heJ⟩).1 with
        | some x => if hx : x ∈ e.1 then ⟨Sym2.Mem.other hx, trivial⟩ else dflt.head e
        | none => dflt.head e
    else if heP : e.1 ∈ P.edges then
      let ab := e.1.out
      if P.support.idxOf ab.1 < P.support.idxOf ab.2 then ⟨ab.2, trivial⟩ else ⟨ab.1, trivial⟩
    else if e.1 = s(u, v) then ⟨u, trivial⟩
    else dflt.head e
  have hoHead_inc : ∀ e : E(Graph.ofSimpleGraph G), (Graph.ofSimpleGraph G).Inc e.1 (oHead e) := by
    intro e; dsimp only [oHead]; split_ifs with heJ heP hlt huv
    · cases hh : (oJ.head ⟨e.1, heJ⟩).1 with
      | some y =>
        have hlink := oJ.isLink ⟨e.1, heJ⟩
        rcases hlink with ⟨heG, -, x₀, y₀, hadj₀, heq, -, hy₀⟩
        rw [hh] at hy₀
        have hy_eq : y₀ = y := by
          by_cases h0 : y₀ ∈ S
          · simp [h0] at hy₀
          · exact (Option.some.inj (by simpa [h0] using hy₀)).symm
        subst hy_eq
        dsimp only
        exact ⟨x₀, by rw [Graph.ofSimpleGraph_isLink]; exact ⟨heq.trans Sym2.eq_swap, e.2⟩⟩
      | none =>
        have hlink := oJ.isLink ⟨e.1, heJ⟩
        rcases hlink with ⟨heG, ⟨z, hzS, hze⟩, x₀, y₀, hadj₀, heq, hx₀, hy₀⟩
        rw [hh] at hy₀
        have hyS : y₀ ∈ S := by
          by_contra hyn
          simp [hyn] at hy₀
        have hxS : x₀ ∉ S := by
          intro hx
          rcases Sym2.mem_iff.mp (heq ▸ hze) with rfl | rfl <;> exact hzS (by assumption)
        have htail : (oJ.tail ⟨e.1, heJ⟩).1 = some x₀ := by simpa [hxS] using hx₀
        simp only [htail]
        have hx_mem : x₀ ∈ e.1 := heq ▸ Sym2.mem_mk_left x₀ y₀
        rw [dite_eq_left_of_eq_true (eq_true hx_mem)]
        have hoth : Sym2.Mem.other hx_mem = y₀ := by
          rcases Sym2.eq_iff.mp ((Sym2.other_spec hx_mem).trans heq) with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact (hadj₀.ne h1).elim
        rw [hoth]
        exact ⟨x₀, by rw [Graph.ofSimpleGraph_isLink]; exact ⟨heq.trans Sym2.eq_swap, e.2⟩⟩
    · have hab : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      exact ⟨e.1.out.1, by
        rw [Graph.ofSimpleGraph_isLink]; exact ⟨hab.symm.trans Sym2.eq_swap, e.2⟩⟩
    · have hab : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      exact ⟨e.1.out.2, by rw [Graph.ofSimpleGraph_isLink]; exact ⟨hab.symm, e.2⟩⟩
    · dsimp only
      exact ⟨v, by rw [Graph.ofSimpleGraph_isLink]; exact ⟨huv, e.2⟩⟩
    · exact dflt.head_inc e
  let o : (Graph.ofSimpleGraph G).Orientation := Graph.Orientation.ofHead oHead hoHead_inc
  have hagree : ∀ e (heJ : e ∈ E(J)) (heG : e ∈ E(Graph.ofSimpleGraph G)) (x y : V),
      G.Adj x y → e = s(x, y) →
      (oJ.tail ⟨e, heJ⟩).1 = (if x ∈ S then none else some x) →
      (oJ.head ⟨e, heJ⟩).1 = (if y ∈ S then none else some y) →
      (o.tail ⟨e, heG⟩ : V) = x ∧ (o.head ⟨e, heG⟩ : V) = y := by
    intro e heJ heG x y hadj_xy heq ht hh
    have hhead : (o.head ⟨e, heG⟩ : V) = y := by
      simp only [o, Graph.Orientation.ofHead_head, oHead, dite_eq_left_of_eq_true (eq_true heJ)]
      by_cases hyS : y ∈ S
      · have hh' : (oJ.head ⟨e, heJ⟩).1 = none := by simpa [hyS] using hh
        have hxS : x ∉ S := fun hx ↦ by
          obtain ⟨-, ⟨z, hzS, hze⟩⟩ := heJ
          rcases Sym2.mem_iff.mp (heq ▸ hze) with rfl | rfl <;> exact hzS (by assumption)
        have ht' : (oJ.tail ⟨e, heJ⟩).1 = some x := by simpa [hxS] using ht
        simp only [hh', ht']
        have hxm : x ∈ e := heq ▸ Sym2.mem_mk_left x y
        rw [dite_eq_left_of_eq_true (eq_true hxm)]
        rcases Sym2.eq_iff.mp ((Sym2.other_spec hxm).trans heq) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact (hadj_xy.ne h1).elim
      · have hh' : (oJ.head ⟨e, heJ⟩).1 = some y := by simpa [hyS] using hh
        simp [hh']
    refine ⟨?_, hhead⟩
    have hl := o.isLink ⟨e, heG⟩
    rw [hhead, Graph.ofSimpleGraph_isLink] at hl
    rcases Sym2.eq_iff.mp (hl.1.symm.trans heq) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact (hadj_xy.ne h2.symm).elim
  have hagree_rev : ∀ e (heJ : e ∈ E(J)) (heG : e ∈ E(Graph.ofSimpleGraph G)) (x y : V),
      G.Adj x y → e = s(x, y) →
      (oJ.reverse.tail ⟨e, heJ⟩).1 = (if x ∈ S then none else some x) →
      (oJ.reverse.head ⟨e, heJ⟩).1 = (if y ∈ S then none else some y) →
      (o.reverse.tail ⟨e, heG⟩ : V) = x ∧ (o.reverse.head ⟨e, heG⟩ : V) = y := by
    intro e heJ heG x y hadj_xy heq ht hh
    rw [Graph.Orientation.reverse_tail] at ht ⊢
    rw [Graph.Orientation.reverse_head] at hh ⊢
    exact (hagree e heJ heG y x hadj_xy.symm (heq.trans Sym2.eq_swap) hh ht).symm
  have hP_step : ∀ k (hk : k < P.length),
      (o.tail ⟨s(P.getVert k, P.getVert (k + 1)),
        G.mem_edgeSet.mpr (P.adj_getVert_succ hk)⟩ : V) = P.getVert k ∧
      (o.head ⟨s(P.getVert k, P.getVert (k + 1)),
        G.mem_edgeSet.mpr (P.adj_getVert_succ hk)⟩ : V) = P.getVert (k + 1) := by
    have getVert_edge_mem : ∀ {a b : V} (w : G.Walk a b) {m : ℕ}, m < w.length →
        s(w.getVert m, w.getVert (m + 1)) ∈ w.edges := by
      intro a b w
      induction w with
      | nil => intro _ hm; simp at hm
      | cons _ q ih =>
        intro m hm
        cases m with
        | zero => simp
        | succ m' => simp [ih (Nat.lt_of_succ_lt_succ hm)]
    intro k hk
    have hadj_k : G.Adj (P.getVert k) (P.getVert (k + 1)) := P.adj_getVert_succ hk
    have heP : s(P.getVert k, P.getVert (k + 1)) ∈ P.edges := getVert_edge_mem P hk
    have hneJ : s(P.getVert k, P.getVert (k + 1)) ∉ E(J) := fun heJ ↦ by
      obtain ⟨-, ⟨z, hzS, hze⟩⟩ := heJ
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact hzS (P.getVert_mem_support k)
      · exact hzS (P.getVert_mem_support (k + 1))
    have hhead : (o.head ⟨s(P.getVert k, P.getVert (k + 1)),
        G.mem_edgeSet.mpr hadj_k⟩ : V) = P.getVert (k + 1) := by
      simp only [o, Graph.Orientation.ofHead_head, oHead,
        dite_eq_right_of_eq_false (eq_false hneJ), dite_eq_left_of_eq_true (eq_true heP)]
      set ab := s(P.getVert k, P.getVert (k + 1)).out
      have hab : s(ab.1, ab.2) = s(P.getVert k, P.getVert (k + 1)) := Quot.out_eq _
      have hi1 := walk_idxOf_getVert_of_isPath hP_p hk.le
      have hi2 := walk_idxOf_getVert_of_isPath hP_p (Nat.succ_le_of_lt hk)
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hi1, hi2]; simp
      · rw [h1, h2, hi1, hi2]; simp
    refine ⟨?_, hhead⟩
    have hl := o.isLink ⟨s(P.getVert k, P.getVert (k + 1)), G.mem_edgeSet.mpr hadj_k⟩
    rw [hhead, Graph.ofSimpleGraph_isLink] at hl
    rcases Sym2.eq_iff.mp hl.1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.symm
    · exact (hadj_k.ne h1).elim
  have hP_walk : ∀ i j, i ≤ j → j ≤ P.length →
      o.edist ⟨P.getVert i, trivial⟩ ⟨P.getVert j, trivial⟩ ≤ j - i := by
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hres : ∀ d, i + d ≤ P.length →
        o.edist ⟨P.getVert i, trivial⟩ ⟨P.getVert (i + d), trivial⟩ ≤ d := by
      intro d hd
      induction d with
      | zero => simp
      | succ k ih =>
        have hk : i + k < P.length := by omega
        have hstep := hP_step (i + k) hk
        have he1 : o.edist ⟨P.getVert (i + k), trivial⟩ ⟨P.getVert (i + k + 1), trivial⟩ ≤ 1 := by
          have ha : o.Hom ⟨P.getVert (i + k), trivial⟩ ⟨P.getVert (i + k + 1), trivial⟩ :=
            ⟨⟨s(P.getVert (i + k), P.getVert (i + k + 1)),
              G.mem_edgeSet.mpr (P.adj_getVert_succ hk)⟩,
              Subtype.ext hstep.1, Subtype.ext hstep.2⟩
          exact (Graph.Orientation.edist_le_length
            ((TauCeti.ArrowWalk.nil _).cons ha)).trans (by simp)
        exact (o.edist_triangle _ _ _).trans
          ((add_le_add (ih (by omega)) he1).trans (by simp))
    simpa [Nat.add_sub_cancel_left] using hres d hj
  have huv_edist : o.edist ⟨v, trivial⟩ ⟨u, trivial⟩ ≤ 1 := by
    have hneJ : s(u, v) ∉ E(J) := fun heJ ↦ by
      obtain ⟨-, ⟨z, hzS, hze⟩⟩ := heJ
      rcases Sym2.mem_iff.mp hze with rfl | rfl <;> exact hzS (by assumption)
    have hhead : (o.head ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ : V) = u := by
      simp [o, oHead, hneJ, hP_not_uv]
    have htail : (o.tail ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ : V) = v := by
      have hl := o.isLink ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      rw [hhead, Graph.ofSimpleGraph_isLink] at hl
      rcases Sym2.eq_iff.mp hl.1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (hadj.ne h2.symm).elim
      · exact h2.symm
    have ha : o.Hom ⟨v, trivial⟩ ⟨u, trivial⟩ :=
      ⟨⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, Subtype.ext htail, Subtype.ext hhead⟩
    exact (Graph.Orientation.edist_le_length ((TauCeti.ArrowWalk.nil _).cons ha)).trans (by simp)
  have hS_edist : ∀ c₁ ∈ S, ∀ c₂ ∈ S, o.edist ⟨c₁, trivial⟩ ⟨c₂, trivial⟩ ≤ 2 * R + 1 := by
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc₁
    obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc₂
    by_cases hij : i ≤ j
    · exact (hP_walk i j hij hj).trans (by exact_mod_cast (by omega : j - i ≤ 2 * R + 1))
    · have h1 := hP_walk i P.length hi (le_refl _)
      have h2 := hP_walk 0 j (Nat.zero_le j) hj
      rw [P.getVert_length] at h1
      rw [P.getVert_zero] at h2
      have htri :=
        (o.edist_triangle ⟨P.getVert i, trivial⟩ ⟨v, trivial⟩ ⟨P.getVert j, trivial⟩).trans
          (add_le_add h1 ((o.edist_triangle ⟨v, trivial⟩ ⟨u, trivial⟩ ⟨P.getVert j, trivial⟩).trans
            (add_le_add huv_edist h2)))
      exact htri.trans (by exact_mod_cast (by omega : (P.length - i) + (1 + (j - 0)) ≤ 2 * R + 1))
  have hnoneJ : none ∈ V(J) := Or.inl rfl
  have hto_S : ∀ x : V, ∃ c ∈ S, o.edist ⟨x, trivial⟩ ⟨c, trivial⟩ ≤ R * (R + 1) := by
    intro x
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, by simp⟩
    · have hxJ : some x ∈ V(J) := Or.inr ⟨x, hxS, rfl⟩
      have hd_le : oJ.edist ⟨some x, hxJ⟩ ⟨none, hnoneJ⟩ ≤ R * (R + 1) := by
        rw [← oJ.natCast_dist_eq_edist_of_isStronglyConnected hoJ_sc]
        exact_mod_cast (hoJ_dist ⟨some x, hxJ⟩).2
      obtain ⟨w, hw_p, hw_len⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp hd_le
      obtain ⟨c, hcS, wG, hwG_fo, hwG_len⟩ := cycleContract_lift_to_none hagree hxS
        (oJ.forgetWalk w) ((oJ.isPath_forgetWalk_iff w).mpr hw_p)
        (oJ.followsOrientation_forgetWalk w)
      have h_eq_len : (wG.toOriented hwG_fo trivial).length = w.length :=
        (Graph.Walk.length_toOriented wG hwG_fo trivial).trans
          (hwG_len.trans (oJ.length_forgetWalk w))
      refine ⟨c, hcS, (o.edist_le_length (wG.toOriented hwG_fo trivial)).trans ?_⟩
      exact_mod_cast h_eq_len ▸ hw_len
  have hfrom_S : ∀ y : V, ∃ c ∈ S, o.edist ⟨c, trivial⟩ ⟨y, trivial⟩ ≤ R * (R + 1) := by
    intro y
    by_cases hyS : y ∈ S
    · exact ⟨y, hyS, by simp⟩
    · have hyJ : some y ∈ V(J) := Or.inr ⟨y, hyS, rfl⟩
      have hd_le : oJ.edist ⟨none, hnoneJ⟩ ⟨some y, hyJ⟩ ≤ R * (R + 1) := by
        rw [← oJ.natCast_dist_eq_edist_of_isStronglyConnected hoJ_sc]
        exact_mod_cast (hoJ_dist ⟨some y, hyJ⟩).1
      obtain ⟨w, hw_p, hw_len⟩ := Graph.Orientation.edist_le_iff_exists_isPath.mp hd_le
      let w' := (oJ.forgetWalk w).reverse
      obtain ⟨c, hcS, wG, hwG_fo, hwG_len⟩ := cycleContract_lift_to_none hagree_rev hyS w'
        ((Graph.Walk.isPath_reverse _).mpr ((oJ.isPath_forgetWalk_iff w).mpr hw_p))
        ((Graph.Walk.followsOrientation_reverse _).mpr (oJ.followsOrientation_forgetWalk w))
      have hwG_rev_fo : wG.reverse.FollowsOrientation o := by
        simpa [Graph.Orientation.reverse_reverse] using
          (Graph.Walk.followsOrientation_reverse (o := o.reverse) wG).mpr hwG_fo
      have h_eq_len : (wG.reverse.toOriented hwG_rev_fo trivial).length = w.length :=
        (Graph.Walk.length_toOriented wG.reverse hwG_rev_fo trivial).trans
          ((Graph.Walk.length_reverse wG).trans
            (hwG_len.trans (by simp [w', Graph.Orientation.length_forgetWalk])))
      refine ⟨c, hcS, (o.edist_le_length (wG.reverse.toOriented hwG_rev_fo trivial)).trans ?_⟩
      exact_mod_cast h_eq_len ▸ hw_len
  have hall_edist : ∀ x y : V(Graph.ofSimpleGraph G),
      o.edist x y ≤ (2 * R ^ 2 + 4 * R + 1 : ℕ) := by
    rintro ⟨x, -⟩ ⟨y, -⟩
    obtain ⟨c₁, hc₁, h1⟩ := hto_S x
    obtain ⟨c₂, hc₂, h2⟩ := hfrom_S y
    have hmid := hS_edist c₁ hc₁ c₂ hc₂
    have htri := (o.edist_triangle ⟨x, trivial⟩ ⟨c₁, trivial⟩ ⟨y, trivial⟩).trans
      (add_le_add h1 ((o.edist_triangle ⟨c₁, trivial⟩ ⟨c₂, trivial⟩ ⟨y, trivial⟩).trans
        (add_le_add hmid h2)))
    refine htri.trans ?_
    exact_mod_cast
      (by ring_nf; omega : R * (R + 1) + (2 * R + 1 + R * (R + 1)) ≤ 2 * R ^ 2 + 4 * R + 1)
  have hsc : @Quiver.IsStronglyConnected V(Graph.ofSimpleGraph G) ⟨o.Hom⟩ := fun x y ↦ by
    obtain ⟨w, _⟩ := Graph.Orientation.edist_le_iff_exists_arrowWalk.mp (hall_edist x y)
    exact ⟨w⟩
  refine ⟨o, hsc, ?_⟩
  rw [Graph.Orientation.diam_le_iff_of_isStronglyConnected hsc]
  intro x y
  rw [← Nat.cast_le (α := ℕ∞), o.natCast_dist_eq_edist_of_isStronglyConnected hsc]
  exact hall_edist x y

/-- Lemma 2.5: If an edge `uv` of a finite connected bridgeless simple
graph `G` has covering radius at most `R`, then `G.orientedDiam ≤ 2 * R ^ 2 + 4 * R + 1`. -/
theorem lem_edge_cover [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hbridge : ∀ e, ¬ G.IsBridge e) {u v : V} (hadj : G.Adj u v) {R : ℕ}
    (hcov : edgeCoverRadius G u v ≤ R) : G.orientedDiam ≤ 2 * R ^ 2 + 4 * R + 1 := by
  obtain ⟨o, hsc, hdiam⟩ := lem_edge_cover_orientation hG hbridge hadj hcov
  have h2 := isEdgeConnected_two_of_connected_bridgeless G hG hbridge
  exact (h2.orientedDiam_le_graphOrientation_diam o hsc).trans hdiam

end EdgeCoverLemma

end Papers.arxiv_2610_09648
