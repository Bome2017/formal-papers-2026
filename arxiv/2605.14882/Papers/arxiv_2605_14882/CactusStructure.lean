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

public import Papers.arxiv_2605_14882.CactusCycles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Single-Cut Gluing and Cycle-Branch Decomposition for `k`-Cacti

This module develops single-cut gluing laws (`singleCutCycleEquiv`,
`cycleCount_eq_add_of_single_cut`, `isConnected_iff_of_single_cut`, `isKCactus_iff_of_single_cut`,
`isLinearKCactus_iff_of_single_cut`) and the canonical cycle-branch decomposition `branchAt H C v`
of a `k`-cactus around any Berge cycle `C` (Lemma 2.7(b)), in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `singleCutCycleEquiv`, `cycleCount_eq_add_of_single_cut`, `isConnected_iff_of_single_cut`,
  `isKCactus_iff_of_single_cut`, `isLinearKCactus_iff_of_single_cut`.
- `BergeCycle.isConnected_toHypergraph`, `branchAt`,
  `IsKCactus.not_vertReachable_spanningSub_diff_of_ne`, `IsKCactus.cycle_inter_branchAt_vertexSet`,
  `IsKCactus.disjoint_branchAt_vertexSet`, `IsKCactus.disjoint_branchAt_edgeSet`,
  `IsKCactus.biUnion_branchAt_vertexSet`, `IsKCactus.edgeSet_eq_cycle_union_biUnion_branchAt`,
  `IsKCactus.incEdges_eq_cycle_union_branchAt`, `IsKCactus.isKCactus_branchAt`,
  `IsLinearKCactus.isLinearKCactus_branchAt`, `IsKCactus.size_eq_length_add_sum_branchAt_size`,
  `IsKCactus.cycleCount_eq_one_add_sum_branchAt`.

## Source correspondence

- `MatchingII-pert20260514.tex`, Lemma 2.7(b) (eq. (2), lines 1075–1106).
-/

public section

open Hypergraph
open scoped Finset

namespace Papers.arxiv_2605_14882

section SingleCutGluing

variable {V : Type*} {k : ℕ} {H H₁ H₂ : Hypergraph V} {v : V}

private def liftWalkOfMemEdges {G₁ G₂ : Hypergraph V} :
    ∀ {a b : V} (w : G₁.Walk a b), b ∈ V(G₂) → (∀ e ∈ w.edges, e ∈ E(G₂)) → G₂.Walk a b
  | _, _, .nil _, hb, _ => .nil hb
  | _, _, .cons e _ ha hc hac p, hb, hE =>
    .cons e (hE e List.mem_cons_self) ha hc hac
      (liftWalkOfMemEdges p hb fun f hf ↦ hE f (List.mem_cons_of_mem _ hf))

private lemma liftWalkOfMemEdges_vertices {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkOfMemEdges w hb hE).vertices = w.vertices := by
  induction w <;> simp [liftWalkOfMemEdges, *]

private lemma liftWalkOfMemEdges_edges {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkOfMemEdges w hb hE).edges = w.edges := by
  induction w <;> simp [liftWalkOfMemEdges, *]

private lemma liftWalkOfMemEdges_inc {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    walkCycleInc (liftWalkOfMemEdges w hb hE) = walkCycleInc w := by
  induction w <;> simp [liftWalkOfMemEdges, *]

private lemma reach_left_of_mem_edges' {G : Hypergraph V} :
    ∀ {a b : V} (w : G.Walk a b) {f : Set V}, f ∈ w.edges → ∀ z ∈ f, G.VertReachable a z
  | _, _, .nil _, _, hf, _, _ => by simp at hf
  | _, _, .cons e he ha hb _ p, _, hf, z, hzf => (List.mem_cons.mp hf).elim
      (fun hfe ↦ VertReachable.of_mem_edgeSet he ha (hfe ▸ hzf))
      fun hfp ↦ (VertReachable.of_mem_edgeSet he ha hb).trans (reach_left_of_mem_edges' p hfp z hzf)

private noncomputable def liftCycleOfMemEdges {G₁ G₂ : Hypergraph V} (hsub : G₂.IsSubhypergraph G₁)
    {C : BergeCycle G₁} (hE : C.edgeSet ⊆ E(G₂)) :
    {C₂ : BergeCycle G₂ // C₂.ofSubhypergraph hsub = C} := by
  classical
  have hex : ∃ C₂ : BergeCycle G₂, C₂.ofSubhypergraph hsub = C := by
    rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
    have hwE : ∀ e ∈ w.edges, e ∈ E(G₂) := fun e he ↦
      hE (by rw [BergeCycle.edgeSet_ofWalk]; exact he)
    have hu₂ : u ∈ V(G₂) := by
      cases w with
      | nil _ => simp at hw
      | cons e _ hu _ _ _ => exact G₂.mem_vertexSet_of_mem_edgeSet (hwE e List.mem_cons_self) hu
    let w₂ := liftWalkOfMemEdges w hu₂ hwE
    have hw₂ : w₂.IsCycle := by
      rw [Walk.isCycle_iff, ← w₂.length_edges, liftWalkOfMemEdges_edges,
        liftWalkOfMemEdges_vertices, w.length_edges, ← Walk.isCycle_iff]; exact hw
    exact ⟨BergeCycle.ofWalk w₂ hw₂, BergeCycle.ext (liftWalkOfMemEdges_inc w hu₂ hwE)⟩
  exact ⟨hex.choose, hex.choose_spec⟩

private lemma split_walk_at {G : Hypergraph V} :
    ∀ {a b x : V} (p : G.Walk a b), x ∈ p.vertices →
      ∃ (p₁ : G.Walk a x) (p₂ : G.Walk x b), p₁.append p₂ = p
  | _, _, _, .nil ha, hx => by
    simp only [Walk.vertices_nil, List.mem_singleton] at hx; subst hx; exact ⟨.nil ha, .nil ha, rfl⟩
  | _, _, x, .cons e he ha hc hac q, hx => by
    rcases List.mem_cons.mp hx with rfl | hxq
    · exact ⟨.nil (G.mem_vertexSet_of_mem_edgeSet he ha), .cons e he ha hc hac q, rfl⟩
    · obtain ⟨q₁, q₂, hq⟩ := split_walk_at q hxq; exact ⟨.cons e he ha hc hac q₁, q₂, hq ▸ rfl⟩

private lemma eq_cut_of_mem_both (hV_inter : V(H₁) ∩ V(H₂) = {v}) {x : V}
    (hx₁ : x ∈ V(H₁)) (hx₂ : x ∈ V(H₂)) : x = v :=
  Set.mem_singleton_iff.mp (hV_inter ▸ (⟨hx₁, hx₂⟩ : x ∈ V(H₁) ∩ V(H₂)))

private lemma mem_tail_of_cross (hV_inter : V(H₁) ∩ V(H₂) = {v})
    (hE_union : E(H) = E(H₁) ∪ E(H₂)) : ∀ {a b : V} (q : H.Walk a b),
      ((a ∉ V(H₂) ∧ b ∈ V(H₂)) ∨ (a ∉ V(H₁) ∧ b ∈ V(H₁))) → v ∈ q.vertices.tail
  | _, _, .nil _, h => h.elim (fun ⟨h1, h2⟩ ↦ (h1 h2).elim) (fun ⟨h1, h2⟩ ↦ (h1 h2).elim)
  | a, b, .cons (v := c) e he ha hc _ r, h => by
    simp only [Walk.vertices_cons, List.tail_cons]
    rcases h with ⟨ha₂, hb₂⟩ | ⟨ha₁, hb₁⟩
    · have he₁ : e ∈ E(H₁) :=
        (hE_union ▸ he).resolve_right fun he₂ ↦ ha₂ (H₂.mem_vertexSet_of_mem_edgeSet he₂ ha)
      have hc₁ : c ∈ V(H₁) := H₁.mem_vertexSet_of_mem_edgeSet he₁ hc
      by_cases hcv : c = v
      · exact hcv ▸ r.start_mem_vertices
      · exact List.mem_of_mem_tail (mem_tail_of_cross hV_inter hE_union r
          (Or.inl ⟨fun hc₂ ↦ hcv (eq_cut_of_mem_both hV_inter hc₁ hc₂), hb₂⟩))
    · have he₂ : e ∈ E(H₂) :=
        (hE_union ▸ he).resolve_left fun he₁ ↦ ha₁ (H₁.mem_vertexSet_of_mem_edgeSet he₁ ha)
      have hc₂ : c ∈ V(H₂) := H₂.mem_vertexSet_of_mem_edgeSet he₂ hc
      by_cases hcv : c = v
      · exact hcv ▸ r.start_mem_vertices
      · exact List.mem_of_mem_tail (mem_tail_of_cross hV_inter hE_union r
          (Or.inr ⟨fun hc₁ ↦ hcv (eq_cut_of_mem_both hV_inter hc₁ hc₂), hb₁⟩))

private lemma cycle_edges_side_of_single_cut (hV_inter : V(H₁) ∩ V(H₂) = {v})
    (hE_union : E(H) = E(H₁) ∪ E(H₂)) {u : V} (w : H.Walk u u) (hw : w.IsCycle) :
    (∀ e ∈ w.edges, e ∈ E(H₁)) ∨ (∀ e ∈ w.edges, e ∈ E(H₂)) := by
  by_contra hboth; push Not at hboth
  obtain ⟨⟨e₁, he₁w, he₁_not₁⟩, ⟨e₂, he₂w, he₂_not₂⟩⟩ := hboth
  have he₁_in₂ : e₁ ∈ E(H₂) := (hE_union ▸ w.mem_edgeSet_of_mem_edges he₁w).resolve_left he₁_not₁
  have he₂_in₁ : e₂ ∈ E(H₁) := (hE_union ▸ w.mem_edgeSet_of_mem_edges he₂w).resolve_right he₂_not₂
  obtain ⟨x₁, hx₁w, y₁, hy₁w, hxy₁, hx₁e₁, hy₁e₁⟩ := w.exists_mem_vertices_of_mem_edges he₁w
  obtain ⟨x₂, hx₂w, y₂, hy₂w, hxy₂, hx₂e₂, hy₂e₂⟩ := w.exists_mem_vertices_of_mem_edges he₂w
  have hex_z₂ : ∃ z₂ ∈ w.vertices, z₂ ∈ V(H₂) ∧ z₂ ∉ V(H₁) := by
    by_cases hxv : x₁ = v
    · exact ⟨y₁, hy₁w, H₂.mem_vertexSet_of_mem_edgeSet he₁_in₂ hy₁e₁, fun hy₁_in₁ ↦
        hxy₁ (hxv.trans (eq_cut_of_mem_both hV_inter hy₁_in₁
          (H₂.mem_vertexSet_of_mem_edgeSet he₁_in₂ hy₁e₁)).symm)⟩
    · exact ⟨x₁, hx₁w, H₂.mem_vertexSet_of_mem_edgeSet he₁_in₂ hx₁e₁, fun hx₁_in₁ ↦
        hxv (eq_cut_of_mem_both hV_inter hx₁_in₁ (H₂.mem_vertexSet_of_mem_edgeSet he₁_in₂ hx₁e₁))⟩
  have hex_z₁ : ∃ z₁ ∈ w.vertices, z₁ ∈ V(H₁) ∧ z₁ ∉ V(H₂) := by
    by_cases hxv : x₂ = v
    · exact ⟨y₂, hy₂w, H₁.mem_vertexSet_of_mem_edgeSet he₂_in₁ hy₂e₂, fun hy₂_in₂ ↦
        hxy₂ (hxv.trans (eq_cut_of_mem_both hV_inter
          (H₁.mem_vertexSet_of_mem_edgeSet he₂_in₁ hy₂e₂) hy₂_in₂).symm)⟩
    · exact ⟨x₂, hx₂w, H₁.mem_vertexSet_of_mem_edgeSet he₂_in₁ hx₂e₂, fun hx₂_in₂ ↦
        hxv (eq_cut_of_mem_both hV_inter (H₁.mem_vertexSet_of_mem_edgeSet he₂_in₁ hx₂e₂) hx₂_in₂)⟩
  obtain ⟨z₁, hz₁w, hz₁₁, hz₁_not₂⟩ := hex_z₁; obtain ⟨z₂, hz₂w, hz₂₂, hz₂_not₁⟩ := hex_z₂
  cases w with
  | nil _ => simp at hw
  | @cons _ v₀ _ e₀ he₀ hu₀ hv₀ huv₀ p =>
    have hnd : p.vertices.Nodup := by simpa using hw.2.1
    have hz₁p : z₁ ∈ p.vertices := (List.mem_cons.mp hz₁w).elim (fun h ↦ h ▸ p.end_mem_vertices) id
    have hz₂p : z₂ ∈ p.vertices := (List.mem_cons.mp hz₂w).elim (fun h ↦ h ▸ p.end_mem_vertices) id
    obtain ⟨p₁, p₂, hp_eq⟩ := split_walk_at p hz₁p
    let w' : H.Walk z₁ z₁ := p₂.append (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p₁)
    have hw'_nd : w'.vertices.tail.Nodup := by
      have hpv : p.vertices = p₁.vertices ++ p₂.vertices.tail := by
        rw [← hp_eq, Walk.vertices_append, ← List.cons_append, ← Walk.vertices_eq_cons_tail]
      simp only [w', Walk.vertices_tail_append, Walk.vertices_cons, List.tail_cons]
      rw [List.nodup_append_comm, ← hpv]; exact hnd
    have hz₂w' : z₂ ∈ w'.vertices := by
      rw [Walk.mem_vertices_append, Walk.vertices_cons, List.mem_cons]
      rw [← hp_eq, Walk.mem_vertices_append] at hz₂p
      exact hz₂p.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl
    obtain ⟨r₁, r₂, hr_eq⟩ := split_walk_at w' hz₂w'
    rw [← hr_eq, Walk.vertices_tail_append, List.nodup_append] at hw'_nd
    exact hw'_nd.2.2 _ (mem_tail_of_cross hV_inter hE_union r₁ (Or.inl ⟨hz₁_not₂, hz₂₂⟩))
      _ (mem_tail_of_cross hV_inter hE_union r₂ (Or.inr ⟨hz₂_not₁, hz₁₁⟩)) rfl

/-- When `H` is glued from `H₁` and `H₂` along a single cut vertex `v`, every unoriented Berge cycle
of `H` lies uniquely in `H₁` or in `H₂`. -/
@[nolint defsWithUnderscore]
noncomputable def singleCutCycleEquiv (hV_union : V(H) = V(H₁) ∪ V(H₂))
    (hV_inter : V(H₁) ∩ V(H₂) = {v}) (hE_union : E(H) = E(H₁) ∪ E(H₂)) :
    BergeCycle H ≃ BergeCycle H₁ ⊕ BergeCycle H₂ := by
  have hsub₁ : H₁.IsSubhypergraph H :=
    isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_left, hE_union ▸ Set.subset_union_left⟩
  have hsub₂ : H₂.IsSubhypergraph H :=
    isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_right, hE_union ▸ Set.subset_union_right⟩
  have hno_cross : ∀ (C₁ : BergeCycle H₁) (C₂ : BergeCycle H₂), C₁.edgeSet ≠ C₂.edgeSet := by
    intro C₁ C₂ hed; rcases C₁.exists_eq_ofWalk with ⟨a, w, hw, rfl⟩
    cases w with
    | nil _ => simp at hw
    | cons e he ha hb hab _ =>
      have he₂ : e ∈ E(H₂) := C₂.edgeSet_subset (hed ▸ by rw [BergeCycle.edgeSet_ofWalk]; simp)
      exact hab ((eq_cut_of_mem_both hV_inter (H₁.mem_vertexSet_of_mem_edgeSet he ha)
        (H₂.mem_vertexSet_of_mem_edgeSet he₂ ha)).trans
        (eq_cut_of_mem_both hV_inter (H₁.mem_vertexSet_of_mem_edgeSet he hb)
          (H₂.mem_vertexSet_of_mem_edgeSet he₂ hb)).symm)
  refine (Equiv.ofBijective (Sum.elim (BergeCycle.ofSubhypergraph hsub₁)
      (BergeCycle.ofSubhypergraph hsub₂)) ⟨?_, ?_⟩).symm
  · rintro (C₁ | C₁) (C₂ | C₂) heq
    · exact congrArg Sum.inl (BergeCycle.ofSubhypergraph_injective hsub₁ heq)
    · exact (hno_cross C₁ C₂ (congrArg BergeCycle.edgeSet heq)).elim
    · exact (hno_cross C₂ C₁ (congrArg BergeCycle.edgeSet heq).symm).elim
    · exact congrArg Sum.inr (BergeCycle.ofSubhypergraph_injective hsub₂ heq)
  · intro C; rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
    rcases cycle_edges_side_of_single_cut hV_inter hE_union w hw with h₁ | h₂
    · obtain ⟨C₁, hC₁⟩ := liftCycleOfMemEdges hsub₁
        (C := BergeCycle.ofWalk w hw) (by rw [BergeCycle.edgeSet_ofWalk]; exact h₁)
      exact ⟨Sum.inl C₁, hC₁⟩
    · obtain ⟨C₂, hC₂⟩ := liftCycleOfMemEdges hsub₂
        (C := BergeCycle.ofWalk w hw) (by rw [BergeCycle.edgeSet_ofWalk]; exact h₂)
      exact ⟨Sum.inr C₂, hC₂⟩

@[simp, grind =] theorem singleCutCycleEquiv_symm_inl (hV_union : V(H) = V(H₁) ∪ V(H₂))
    (hV_inter : V(H₁) ∩ V(H₂) = {v}) (hE_union : E(H) = E(H₁) ∪ E(H₂)) (C₁ : BergeCycle H₁) :
    (singleCutCycleEquiv hV_union hV_inter hE_union).symm (Sum.inl C₁) =
      C₁.ofSubhypergraph (isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_left,
        hE_union ▸ Set.subset_union_left⟩) := by unfold singleCutCycleEquiv; rfl

@[simp, grind =] theorem singleCutCycleEquiv_symm_inr (hV_union : V(H) = V(H₁) ∪ V(H₂))
    (hV_inter : V(H₁) ∩ V(H₂) = {v}) (hE_union : E(H) = E(H₁) ∪ E(H₂)) (C₂ : BergeCycle H₂) :
    (singleCutCycleEquiv hV_union hV_inter hE_union).symm (Sum.inr C₂) =
      C₂.ofSubhypergraph (isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_right,
        hE_union ▸ Set.subset_union_right⟩) := by unfold singleCutCycleEquiv; rfl

/-- Single-cut cycle-count additivity: `cycleCount H = cycleCount H₁ + cycleCount H₂`. -/
theorem cycleCount_eq_add_of_single_cut (hV : V(H).Finite)
    (hV_union : V(H) = V(H₁) ∪ V(H₂)) (hV_inter : V(H₁) ∩ V(H₂) = {v})
    (hE_union : E(H) = E(H₁) ∪ E(H₂)) :
    cycleCount H = cycleCount H₁ + cycleCount H₂ := by
  let _ : Finite (BergeCycle H₁) := BergeCycle.finite (hV.subset (hV_union ▸ Set.subset_union_left))
  let _ : Finite (BergeCycle H₂) :=
    BergeCycle.finite (hV.subset (hV_union ▸ Set.subset_union_right))
  rw [cycleCount_def, cycleCount_def, cycleCount_def,
    Nat.card_congr (singleCutCycleEquiv hV_union hV_inter hE_union), @Nat.card_sum _ _ ‹_› ‹_›]

private lemma single_cut_path_to_cut {G G₁ G₂ : Hypergraph V} {a t : V}
    (hInt : V(G₁) ∩ V(G₂) = {t}) (hE : E(G) = E(G₁) ∪ E(G₂)) (ht₁ : t ∈ V(G₁))
    (ha : a ∈ V(G₁)) (q : G.Walk a t) (hq : q.IsPath) : G₁.VertReachable a t := by
  induction q with
  | nil _ => exact VertReachable.refl ht₁
  | @cons x y z e he hx hy _ r ih =>
    have hnot : x ∉ r.vertices := (List.nodup_cons.mp hq.1).1
    have hxz : x ≠ z := fun h ↦ hnot (h ▸ r.end_mem_vertices)
    have hx₂ : x ∉ V(G₂) := fun hx₂_in ↦ hxz (eq_cut_of_mem_both hInt ha hx₂_in)
    have he₁ : e ∈ E(G₁) :=
      (hE ▸ he).resolve_right fun he₂ ↦ hx₂ (G₂.mem_vertexSet_of_mem_edgeSet he₂ hx)
    exact (VertReachable.of_mem_edgeSet he₁ hx hy).trans
      (ih hInt ht₁ (G₁.mem_vertexSet_of_mem_edgeSet he₁ hy)
        ⟨(List.nodup_cons.mp hq.1).2, (List.nodup_cons.mp hq.2).2⟩)

private lemma vertReachable_of_isSubhypergraph {G₁ G₂ : Hypergraph V} (hsub : G₁.IsSubhypergraph G₂)
    {a b : V} (h : G₁.VertReachable a b) : G₂.VertReachable a b :=
  let ⟨w⟩ := vertReachable_iff_exists_walk.mp h
  vertReachable_iff_exists_walk.mpr ⟨w.ofSubhypergraph hsub⟩

/-- Single-cut connectedness equivalence: `H` is connected iff both `H₁` and `H₂` are connected. -/
theorem isConnected_iff_of_single_cut (hV_union : V(H) = V(H₁) ∪ V(H₂))
    (hV_inter : V(H₁) ∩ V(H₂) = {v}) (hE_union : E(H) = E(H₁) ∪ E(H₂)) :
    H.IsConnected ↔ H₁.IsConnected ∧ H₂.IsConnected := by
  have hv_mem : v ∈ V(H₁) ∩ V(H₂) := hV_inter.symm ▸ Set.mem_singleton v
  obtain ⟨hv₁, hv₂⟩ := hv_mem
  have hsub₁ : H₁.IsSubhypergraph H :=
    isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_left, hE_union ▸ Set.subset_union_left⟩
  have hsub₂ : H₂.IsSubhypergraph H :=
    isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_right, hE_union ▸ Set.subset_union_right⟩
  constructor
  · intro hconn; rw [isConnected_iff_exists_isPath] at hconn
    refine ⟨⟨⟨v, hv₁⟩, fun a ha b hb ↦ ?_⟩, ⟨⟨v, hv₂⟩, fun a ha b hb ↦ ?_⟩⟩
    · obtain ⟨qa, hqa⟩ := hconn.2 (hsub₁.1 ha) (hsub₁.1 hv₁)
      obtain ⟨qb, hqb⟩ := hconn.2 (hsub₁.1 hb) (hsub₁.1 hv₁)
      exact (single_cut_path_to_cut hV_inter hE_union hv₁ ha qa hqa).trans
        (single_cut_path_to_cut hV_inter hE_union hv₁ hb qb hqb).symm
    · have hInt' : V(H₂) ∩ V(H₁) = {v} := Set.inter_comm _ _ ▸ hV_inter
      have hE' : E(H) = E(H₂) ∪ E(H₁) := Set.union_comm _ _ ▸ hE_union
      obtain ⟨qa, hqa⟩ := hconn.2 (hsub₂.1 ha) (hsub₂.1 hv₂)
      obtain ⟨qb, hqb⟩ := hconn.2 (hsub₂.1 hb) (hsub₂.1 hv₂)
      exact (single_cut_path_to_cut hInt' hE' hv₂ ha qa hqa).trans
        (single_cut_path_to_cut hInt' hE' hv₂ hb qb hqb).symm
  · rintro ⟨hc₁, hc₂⟩
    have hreach_v : ∀ x ∈ V(H), H.VertReachable x v := fun x hx ↦
      (hV_union ▸ hx).elim (fun hx₁ ↦ vertReachable_of_isSubhypergraph hsub₁ (hc₁.2 hx₁ hv₁))
        (fun hx₂ ↦ vertReachable_of_isSubhypergraph hsub₂ (hc₂.2 hx₂ hv₂))
    exact ⟨⟨v, hsub₁.1 hv₁⟩, fun x hx y hy ↦ (hreach_v x hx).trans (hreach_v y hy).symm⟩

/-- Single-cut `k`-cactus gluing law: `H` is a `k`-cactus iff both `H₁` and `H₂` are `k`-cacti. -/
theorem isKCactus_iff_of_single_cut (hV_union : V(H) = V(H₁) ∪ V(H₂))
    (hV_inter : V(H₁) ∩ V(H₂) = {v}) (hE_union : E(H) = E(H₁) ∪ E(H₂)) :
    IsKCactus k H ↔ IsKCactus k H₁ ∧ IsKCactus k H₂ := by
  have hsub₁ : H₁.IsSubhypergraph H :=
    isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_left, hE_union ▸ Set.subset_union_left⟩
  have hsub₂ : H₂.IsSubhypergraph H :=
    isSubhypergraph_iff.mpr ⟨hV_union ▸ Set.subset_union_right, hE_union ▸ Set.subset_union_right⟩
  have hfin_iff : V(H).Finite ↔ V(H₁).Finite ∧ V(H₂).Finite := by rw [hV_union, Set.finite_union]
  have hunif_iff : H.IsUniform k ↔ H₁.IsUniform k ∧ H₂.IsUniform k := by
    simp only [isUniform_def, hE_union, Set.mem_union]
    exact ⟨fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩,
      fun ⟨h₁, h₂⟩ e he ↦ he.elim (h₁ e) (h₂ e)⟩
  have hconn_iff := isConnected_iff_of_single_cut hV_union hV_inter hE_union
  constructor
  · intro hH
    obtain ⟨hV₁, hV₂⟩ := hfin_iff.mp hH.1; obtain ⟨hu₁, hu₂⟩ := hunif_iff.mp hH.2.1
    obtain ⟨hc₁, hc₂⟩ := hconn_iff.mp hH.2.2.1
    exact ⟨⟨hV₁, hu₁, hc₁, fun C₁ D₁ hne ↦ by
        simpa using hH.ncard_inter_vertexSet_le_one
          (fun h ↦ hne (BergeCycle.ofSubhypergraph_injective hsub₁ h))⟩,
      ⟨hV₂, hu₂, hc₂, fun C₂ D₂ hne ↦ by
        simpa using hH.ncard_inter_vertexSet_le_one
          (fun h ↦ hne (BergeCycle.ofSubhypergraph_injective hsub₂ h))⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨hfin_iff.mpr ⟨h₁.1, h₂.1⟩, hunif_iff.mpr ⟨h₁.2.1, h₂.2.1⟩,
      hconn_iff.mpr ⟨h₁.2.2.1, h₂.2.2.1⟩, fun C D hne ↦ ?_⟩
    let eqv := singleCutCycleEquiv hV_union hV_inter hE_union
    have hC := (eqv.symm_apply_apply C).symm; have hD := (eqv.symm_apply_apply D).symm
    rcases hCe : eqv C with C₁ | C₂ <;> rcases hDe : eqv D with D₁ | D₂
    · rw [hCe] at hC; rw [hDe] at hD
      rw [hC, hD, singleCutCycleEquiv_symm_inl, singleCutCycleEquiv_symm_inl,
        BergeCycle.ofSubhypergraph_vertexSet, BergeCycle.ofSubhypergraph_vertexSet]
      exact h₁.ncard_inter_vertexSet_le_one (fun h ↦ hne (by rw [hC, hD, h]))
    · rw [hCe] at hC; rw [hDe] at hD
      rw [hC, hD, singleCutCycleEquiv_symm_inl, singleCutCycleEquiv_symm_inr,
        BergeCycle.ofSubhypergraph_vertexSet, BergeCycle.ofSubhypergraph_vertexSet]
      have hsub_v : C₁.vertexSet ∩ D₂.vertexSet ⊆ {v} :=
        hV_inter ▸ Set.inter_subset_inter C₁.vertexSet_subset D₂.vertexSet_subset
      exact (Set.ncard_le_ncard hsub_v (Set.finite_singleton v)).trans_eq (Set.ncard_singleton v)
    · rw [hCe] at hC; rw [hDe] at hD
      rw [hC, hD, singleCutCycleEquiv_symm_inr, singleCutCycleEquiv_symm_inl,
        BergeCycle.ofSubhypergraph_vertexSet, BergeCycle.ofSubhypergraph_vertexSet]
      have hsub_v : C₂.vertexSet ∩ D₁.vertexSet ⊆ {v} := by
        rw [Set.inter_comm]
        exact hV_inter ▸ Set.inter_subset_inter D₁.vertexSet_subset C₂.vertexSet_subset
      exact (Set.ncard_le_ncard hsub_v (Set.finite_singleton v)).trans_eq (Set.ncard_singleton v)
    · rw [hCe] at hC; rw [hDe] at hD
      rw [hC, hD, singleCutCycleEquiv_symm_inr, singleCutCycleEquiv_symm_inr,
        BergeCycle.ofSubhypergraph_vertexSet, BergeCycle.ofSubhypergraph_vertexSet]
      exact h₂.ncard_inter_vertexSet_le_one (fun h ↦ hne (by rw [hC, hD, h]))

/-- Single-cut linear `k`-cactus gluing law: `H` is a linear `k`-cactus iff both `H₁` and `H₂` are
linear `k`-cacti. -/
theorem isLinearKCactus_iff_of_single_cut (hV_union : V(H) = V(H₁) ∪ V(H₂))
    (hV_inter : V(H₁) ∩ V(H₂) = {v}) (hE_union : E(H) = E(H₁) ∪ E(H₂)) :
    IsLinearKCactus k H ↔ IsLinearKCactus k H₁ ∧ IsLinearKCactus k H₂ := by
  have hlin_iff : H.IsLinear ↔ H₁.IsLinear ∧ H₂.IsLinear := by
    simp only [isLinear_def, hE_union]
    refine ⟨fun h ↦ ⟨fun ⦃e₁⦄ he₁ ⦃e₂⦄ he₂ ↦ h (Or.inl he₁) (Or.inl he₂),
      fun ⦃e₁⦄ he₁ ⦃e₂⦄ he₂ ↦ h (Or.inr he₁) (Or.inr he₂)⟩,
      fun ⟨h₁, h₂⟩ ⦃e₁⦄ he₁ ⦃e₂⦄ he₂ hne ↦ ?_⟩
    rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
    · exact h₁ he₁ he₂ hne
    · exact Set.subsingleton_singleton.anti
        (hV_inter ▸ Set.inter_subset_inter (H₁.subset_vertexSet_of_mem_edgeSet he₁)
          (H₂.subset_vertexSet_of_mem_edgeSet he₂))
    · exact Set.subsingleton_singleton.anti (by
        rw [Set.inter_comm]
        exact hV_inter ▸ Set.inter_subset_inter (H₁.subset_vertexSet_of_mem_edgeSet he₂)
          (H₂.subset_vertexSet_of_mem_edgeSet he₁))
    · exact h₂ he₁ he₂ hne
  rw [isLinearKCactus_iff, isLinearKCactus_iff, isLinearKCactus_iff,
    isKCactus_iff_of_single_cut hV_union hV_inter hE_union, hlin_iff]
  tauto

end SingleCutGluing

section CactusBranchDecomposition

variable {V : Type*} {k : ℕ} {H : Hypergraph V}

/-- Every cycle subhypergraph `C.toHypergraph` is connected. -/
theorem BergeCycle.isConnected_toHypergraph (C : BergeCycle H) : C.toHypergraph.IsConnected := by
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
  have huC : u ∈ V((BergeCycle.ofWalk w hw).toHypergraph) := by
    cases w with
    | nil _ => simp at hw
    | cons e _ hu _ _ _ =>
      rw [BergeCycle.toHypergraph_vertexSet, BergeCycle.mem_vertexSet_iff,
        BergeCycle.edgeSet_ofWalk]
      exact ⟨e, List.mem_cons_self, hu⟩
  let wC := liftWalkOfMemEdges (G₂ := (BergeCycle.ofWalk w hw).toHypergraph) w huC fun e he ↦ by
    rw [BergeCycle.toHypergraph_edgeSet, BergeCycle.edgeSet_ofWalk]; exact he
  have hwCe : wC.edges = w.edges := liftWalkOfMemEdges_edges _ _ _
  have hreach_u : ∀ x ∈ V((BergeCycle.ofWalk w hw).toHypergraph),
      (BergeCycle.ofWalk w hw).toHypergraph.VertReachable u x := by
    intro x hx
    rw [BergeCycle.toHypergraph_vertexSet, BergeCycle.mem_vertexSet_iff,
      BergeCycle.edgeSet_ofWalk] at hx
    obtain ⟨f, hfw, hxf⟩ := hx
    exact reach_left_of_mem_edges' wC (hwCe.symm ▸ hfw) x hxf
  exact ⟨⟨u, huC⟩, fun x hx y hy ↦ (hreach_u x hx).symm.trans (hreach_u y hy)⟩

/-- The branch subhypergraph of `H` rooted at `v` relative to a Berge cycle `C`. -/
@[expose, nolint defsWithUnderscore]
def branchAt (H : Hypergraph V) (C : BergeCycle H) (v : V) : Hypergraph V :=
  (H.spanningSub (E(H) \ C.edgeSet)).induce ((H.spanningSub (E(H) \ C.edgeSet)).componentOf v)

lemma branchAt_def (H : Hypergraph V) (C : BergeCycle H) (v : V) :
    branchAt H C v = (H.spanningSub (E(H) \ C.edgeSet)).induce
      ((H.spanningSub (E(H) \ C.edgeSet)).componentOf v) := rfl

@[simp, grind =] theorem branchAt_vertexSet (H : Hypergraph V) (C : BergeCycle H) (v : V) :
    V(branchAt H C v) = (H.spanningSub (E(H) \ C.edgeSet)).componentOf v := by
  rw [branchAt_def, induce_vertexSet, spanningSub_vertexSet]
  exact Set.inter_eq_self_of_subset_right
    ((H.spanningSub (E(H) \ C.edgeSet)).componentOf_subset_vertexSet v)

@[simp, grind =] theorem branchAt_edgeSet (H : Hypergraph V) (C : BergeCycle H) (v : V) :
    E(branchAt H C v) = {e ∈ E(H) \ C.edgeSet | e ⊆ V(branchAt H C v)} := by
  conv_lhs => rw [branchAt_def]
  rw [induce_edgeSet, spanningSub_eq_of_subset Set.sdiff_subset, branchAt_vertexSet H C v]

theorem branchAt_isSubhypergraph (H : Hypergraph V) (C : BergeCycle H) (v : V) :
    (branchAt H C v).IsSubhypergraph H :=
  ((H.spanningSub (E(H) \ C.edgeSet)).isSubhypergraph_induce _).trans
    (H.isSubhypergraph_spanningSub _)

theorem mem_branchAt_vertexSet_self {C : BergeCycle H} {v : V} (hv : v ∈ C.vertexSet) :
    v ∈ V(branchAt H C v) := by
  rw [branchAt_vertexSet]
  exact (H.spanningSub (E(H) \ C.edgeSet)).mem_componentOf_self (C.vertexSet_subset hv)

theorem disjoint_cycle_branchAt_edgeSet (H : Hypergraph V) (C : BergeCycle H) (v : V) :
    Disjoint C.edgeSet E(branchAt H C v) :=
  Set.disjoint_left.mpr fun _ heC heB ↦ ((branchAt_edgeSet H C v ▸ heB).1).2 heC

private lemma isPath_append_left {G : Hypergraph V} {a b c : V} {p₁ : G.Walk a b} {p₂ : G.Walk b c}
    (hp : (p₁.append p₂).IsPath) : p₁.IsPath := by
  obtain ⟨hvt, hed⟩ := hp
  rw [Walk.vertices_append, ← List.cons_append, ← Walk.vertices_eq_cons_tail] at hvt
  rw [Walk.edges_append] at hed; exact ⟨hvt.of_append_left, hed.of_append_left⟩

private lemma exists_min_return_path {G : Hypergraph V} {S : Set V} :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length ≤ n → p.IsPath → a ∈ S → b ∈ S → a ≠ b →
      ∃ a₁ ∈ S, ∃ b₁ ∈ S, a₁ ≠ b₁ ∧ ∃ q : G.Walk a₁ b₁,
        q.IsPath ∧ ∀ x ∈ q.vertices, x ≠ a₁ → x ≠ b₁ → x ∉ S
  | 0, _, _, p, hn, _, _, _, hab => by
    cases p with | nil _ => exact (hab rfl).elim | cons _ _ _ _ _ _ => simp at hn
  | n + 1, a, b, p, hn, hp, ha, hb, hab => by
    by_cases hint : ∀ x ∈ p.vertices, x ≠ a → x ≠ b → x ∉ S
    · exact ⟨a, ha, b, hb, hab, p, hp, hint⟩
    · push Not at hint; obtain ⟨x, hxp, hxa, hxb, hxS⟩ := hint
      obtain ⟨p₁, p₂, hp_eq⟩ := split_walk_at p hxp
      have hp₂_len : 1 ≤ p₂.length := by
        cases p₂ with | nil _ => exact (hxb rfl).elim | cons _ _ _ _ _ _ => exact Nat.succ_pos _
      have hsum : p₁.length + p₂.length ≤ n + 1 := by rw [← Walk.length_append, hp_eq]; exact hn
      exact exists_min_return_path n p₁ (by omega)
        (isPath_append_left (hp_eq.symm ▸ hp)) ha hxS hxa.symm

/-- Distinct vertices `u ≠ v` of a cycle `C` in a `k`-cactus `H` lie in distinct connected
components of `H.spanningSub (E(H) \ C.edgeSet)`. -/
theorem IsKCactus.not_vertReachable_spanningSub_diff_of_ne (hH : IsKCactus k H)
    {C : BergeCycle H} {u v : V} (hu : u ∈ C.vertexSet) (hv : v ∈ C.vertexSet) (hne : u ≠ v) :
    ¬ (H.spanningSub (E(H) \ C.edgeSet)).VertReachable u v := by
  intro hreach
  obtain ⟨p₀, hp₀⟩ := vertReachable_iff_exists_isPath.mp hreach
  obtain ⟨a, haC, b, hbC, hab, q, hq, hq_int⟩ :=
    exists_min_return_path p₀.length p₀ le_rfl hp₀ hu hv hne
  have hconnC := C.isConnected_toHypergraph; rw [isConnected_iff_exists_isPath] at hconnC
  have hbV : b ∈ V(C.toHypergraph) := by rwa [C.toHypergraph_vertexSet]
  have haV : a ∈ V(C.toHypergraph) := by rwa [C.toHypergraph_vertexSet]
  obtain ⟨r, hr⟩ := hconnC.2 hbV haV
  have hq_len : 1 ≤ q.length := by
    cases q with | nil _ => exact (hab rfl).elim | cons _ _ _ _ _ _ => exact Nat.succ_pos _
  have hr_len : 1 ≤ r.length := by
    cases r with | nil _ => exact (hab.symm rfl).elim | cons _ _ _ _ _ _ => exact Nat.succ_pos _
  let W : H.Walk a a := (q.ofSubhypergraph (H.isSubhypergraph_spanningSub _)).append
    (r.ofSubhypergraph C.isSubhypergraph_toHypergraph)
  have hW_ed : W.edges.Nodup := by
    simp only [W, Walk.edges_append, Walk.edges_ofSubhypergraph]
    refine List.Nodup.append hq.2 hr.2 fun e heq her ↦ ?_
    have heH' := q.mem_edgeSet_of_mem_edges heq
    rw [spanningSub_eq_of_subset Set.sdiff_subset] at heH'
    exact heH'.2 (C.toHypergraph_edgeSet ▸ r.mem_edgeSet_of_mem_edges her)
  have hW_vt : W.vertices.tail.Nodup := by
    simp only [W, Walk.vertices_tail_append, Walk.vertices_ofSubhypergraph]
    have hq_t : q.vertices.tail.Nodup := by
      have h := hq.1; rw [q.vertices_eq_cons_tail, List.nodup_cons] at h; exact h.2
    have hr_t : r.vertices.tail.Nodup := by
      have h := hr.1; rw [r.vertices_eq_cons_tail, List.nodup_cons] at h; exact h.2
    refine List.Nodup.append hq_t hr_t fun x hxq hxr ↦ ?_
    have hxa : x ≠ a := fun h ↦ by
      have hnd := hq.1; rw [q.vertices_eq_cons_tail, List.nodup_cons] at hnd; exact hnd.1 (h ▸ hxq)
    have hxb : x ≠ b := fun h ↦ by
      have hnd := hr.1; rw [r.vertices_eq_cons_tail, List.nodup_cons] at hnd; exact hnd.1 (h ▸ hxr)
    have hxC : x ∈ C.vertexSet := by
      rw [← C.toHypergraph_vertexSet]
      exact r.mem_vertexSet_of_mem_vertices (List.mem_of_mem_tail hxr)
    exact hq_int x (List.mem_of_mem_tail hxq) hxa hxb hxC
  have hW_cyc : W.IsCycle := Walk.isCycle_iff.mpr
    ⟨by simp only [W, Walk.length_append, Walk.length_ofSubhypergraph]; omega, hW_vt, hW_ed⟩
  let D := BergeCycle.ofWalk W hW_cyc
  have hDC : D ≠ C := by
    intro hEq; cases q with
    | nil _ => simp at hq_len
    | cons e he _ _ _ _ =>
      have heD : e ∈ D.edgeSet := by
        rw [BergeCycle.edgeSet_ofWalk, Set.mem_ofPred_eq]
        simp [W, Walk.edges_ofSubhypergraph]
      exact (spanningSub_eq_of_subset Set.sdiff_subset ▸ he).2 (hEq ▸ heD)
  cases r with
  | nil _ => simp at hr_len
  | cons f hf _ _ _ _ =>
    have hfC : f ∈ C.edgeSet := C.toHypergraph_edgeSet ▸ hf
    have hfD : f ∈ D.edgeSet := by
      rw [BergeCycle.edgeSet_ofWalk, Set.mem_ofPred_eq]
      simp [W, Walk.edges_ofSubhypergraph]
    exact Set.disjoint_left.mp (hH.disjoint_edgeSet_of_ne hDC) hfD hfC

/-- For `v ∈ C.vertexSet` in a `k`-cactus `H`, `C.vertexSet ∩ V(branchAt H C v) = {v}`. -/
theorem IsKCactus.cycle_inter_branchAt_vertexSet (hH : IsKCactus k H) {C : BergeCycle H}
    {v : V} (hv : v ∈ C.vertexSet) : C.vertexSet ∩ V(branchAt H C v) = {v} := by
  ext x
  simp only [Set.mem_inter_iff, branchAt_vertexSet, mem_componentOf_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxC, hvx⟩ ↦ by_contra fun hxv ↦
      hH.not_vertReachable_spanningSub_diff_of_ne hv hxC (Ne.symm hxv) hvx, ?_⟩
  rintro rfl
  exact ⟨hv, VertReachable.refl (C.vertexSet_subset hv)⟩

/-- For `u ≠ v` in `C.vertexSet`, `branchAt H C u` and `branchAt H C v` are vertex-disjoint. -/
theorem IsKCactus.disjoint_branchAt_vertexSet (hH : IsKCactus k H) {C : BergeCycle H}
    {u v : V} (hu : u ∈ C.vertexSet) (hv : v ∈ C.vertexSet) (hne : u ≠ v) :
    Disjoint V(branchAt H C u) V(branchAt H C v) := by
  rw [branchAt_vertexSet, branchAt_vertexSet]
  refine ((H.spanningSub (E(H) \ C.edgeSet)).disjoint_or_eq_componentOf u v).resolve_right
    fun heq ↦ hH.not_vertReachable_spanningSub_diff_of_ne hu hv hne
      (((H.spanningSub (E(H) \ C.edgeSet)).componentOf_eq_componentOf_iff
        (C.vertexSet_subset hu)).mp heq)

private lemma two_le_uniform_of_cycle (hH : IsKCactus k H) (C : BergeCycle H) : 2 ≤ k := by
  rcases C.exists_eq_ofWalk with ⟨_, w, hw, _⟩
  cases w with
  | nil _ => simp at hw
  | cons e₀ he₀ ha hb hab _ =>
    have hcard := (hH.isUniform e₀ he₀).2
    have hfin := hH.isUniform.finite_of_mem he₀
    have hle := Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) hfin
    rw [Set.ncard_pair hab] at hle; omega

/-- For `u ≠ v` in `C.vertexSet`, `branchAt H C u` and `branchAt H C v` have disjoint edge sets. -/
theorem IsKCactus.disjoint_branchAt_edgeSet (hH : IsKCactus k H) {C : BergeCycle H}
    {u v : V} (hu : u ∈ C.vertexSet) (hv : v ∈ C.vertexSet) (hne : u ≠ v) :
    Disjoint E(branchAt H C u) E(branchAt H C v) := by
  have hk := two_le_uniform_of_cycle hH C
  rw [Set.disjoint_left]; intro e heu hev
  have he_pos : 0 < e.ncard := by rw [(hH.isUniform e (branchAt_edgeSet _ _ _ ▸ heu).1.1).2]; omega
  obtain ⟨x, hxe⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt he_pos)
  exact Set.disjoint_left.mp (hH.disjoint_branchAt_vertexSet hu hv hne)
    ((branchAt_edgeSet _ _ _ ▸ heu).2 hxe) ((branchAt_edgeSet _ _ _ ▸ hev).2 hxe)

/-- The vertex sets `V(branchAt H C v)` for `v ∈ C.vertexSet` partition `V(H)`. -/
theorem IsKCactus.biUnion_branchAt_vertexSet (hH : IsKCactus k H) (C : BergeCycle H) :
    (⋃ v ∈ C.vertexSet, V(branchAt H C v)) = V(H) := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun v _ ↦ (branchAt_isSubhypergraph H C v).1) ?_
  rcases C.exists_eq_ofWalk with ⟨v₀, w₀, _, hC⟩
  have hv₀C : v₀ ∈ C.vertexSet := C.traceVerts_subset_vertexSet
    (by rw [hC, BergeCycle.traceVerts_ofWalk]; exact w₀.start_mem_vertices)
  have hwalk : ∀ {x y : V}, H.Walk x y → y ∈ (⋃ v ∈ C.vertexSet, V(branchAt H C v)) →
      x ∈ (⋃ v ∈ C.vertexSet, V(branchAt H C v)) := by
    intro x y p hy; induction p with
    | nil _ => exact hy
    | @cons a b _ e he ha hb _ q ih =>
      obtain ⟨v, hvC, hbv⟩ := Set.mem_iUnion₂.mp (ih hy)
      by_cases heC : e ∈ C.edgeSet
      · exact Set.mem_iUnion₂.mpr ⟨a, Set.mem_sUnion_of_mem ha heC,
          mem_branchAt_vertexSet_self (Set.mem_sUnion_of_mem ha heC)⟩
      · refine Set.mem_iUnion₂.mpr ⟨v, hvC, ?_⟩
        rw [branchAt_vertexSet, mem_componentOf_iff] at hbv ⊢
        have heS : e ∈ E(H.spanningSub (E(H) \ C.edgeSet)) :=
          mem_spanningSub_edgeSet_iff.mpr ⟨⟨he, heC⟩, he⟩
        exact hbv.trans (VertReachable.of_mem_edgeSet heS hb ha)
  intro x hx
  obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp (hH.isConnected.2 hx (C.vertexSet_subset hv₀C))
  exact hwalk p (Set.mem_iUnion₂.mpr ⟨v₀, hv₀C, mem_branchAt_vertexSet_self hv₀C⟩)

/-- `E(H)` decomposes into `C.edgeSet` and the branch edge sets `E(branchAt H C v)`. -/
theorem IsKCactus.edgeSet_eq_cycle_union_biUnion_branchAt (hH : IsKCactus k H) (C : BergeCycle H) :
    E(H) = C.edgeSet ∪ ⋃ v ∈ C.vertexSet, E(branchAt H C v) := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) (Set.union_subset C.edgeSet_subset
    (Set.iUnion₂_subset fun v _ ↦ (branchAt_isSubhypergraph H C v).2))
  by_cases heC : e ∈ C.edgeSet
  · exact Or.inl heC
  · right
    have hk := two_le_uniform_of_cycle hH C
    have he_pos : 0 < e.ncard := by rw [(hH.isUniform e he).2]; omega
    obtain ⟨x, hxe⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt he_pos)
    have hxU : x ∈ ⋃ v ∈ C.vertexSet, V(branchAt H C v) :=
      (hH.biUnion_branchAt_vertexSet C).symm ▸ H.mem_vertexSet_of_mem_edgeSet he hxe
    obtain ⟨v, hvC, hxv⟩ := Set.mem_iUnion₂.mp hxU
    refine Set.mem_iUnion₂.mpr ⟨v, hvC, ?_⟩
    rw [branchAt_edgeSet]; refine ⟨⟨he, heC⟩, fun y hye ↦ ?_⟩
    rw [branchAt_vertexSet, mem_componentOf_iff] at hxv ⊢
    have heS : e ∈ E(H.spanningSub (E(H) \ C.edgeSet)) :=
      mem_spanningSub_edgeSet_iff.mpr ⟨⟨he, heC⟩, he⟩
    exact hxv.trans (VertReachable.of_mem_edgeSet heS hxe hye)

/-- For every `v ∈ C.vertexSet`, `H.incEdges v` partitions into cycle and branch incident edges. -/
theorem IsKCactus.incEdges_eq_cycle_union_branchAt (_hH : IsKCactus k H) {C : BergeCycle H}
    {v : V} (_hv : v ∈ C.vertexSet) :
    H.incEdges v = C.toHypergraph.incEdges v ∪ (branchAt H C v).incEdges v := by
  ext e; simp only [mem_incEdges_iff, Set.mem_union, BergeCycle.toHypergraph_edgeSet,
    branchAt_edgeSet, Set.mem_sep_iff]
  refine ⟨fun ⟨he, hve⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨heC, hve⟩ ↦ ⟨C.edgeSet_subset heC, hve⟩)
    (fun ⟨⟨⟨he, _⟩, _⟩, hve⟩ ↦ ⟨he, hve⟩)⟩
  by_cases heC : e ∈ C.edgeSet
  · exact Or.inl ⟨heC, hve⟩
  · refine Or.inr ⟨⟨⟨he, heC⟩, ?_⟩, hve⟩
    rw [branchAt_vertexSet]
    have heS : e ∈ E(H.spanningSub (E(H) \ C.edgeSet)) :=
      mem_spanningSub_edgeSet_iff.mpr ⟨⟨he, heC⟩, he⟩
    exact (H.spanningSub (E(H) \ C.edgeSet)).subset_componentOf_of_mem_edgeSet heS hve

/-- For every `v ∈ C.vertexSet` in a `k`-cactus `H`, `branchAt H C v` is a `k`-cactus. -/
theorem IsKCactus.isKCactus_branchAt (hH : IsKCactus k H) {C : BergeCycle H} {v : V}
    (hv : v ∈ C.vertexSet) : IsKCactus k (branchAt H C v) := by
  have hsub := branchAt_isSubhypergraph H C v
  refine ⟨hH.finite_vertexSet.subset hsub.1, fun e he ↦ hH.isUniform e (hsub.2 he),
    ⟨⟨v, mem_branchAt_vertexSet_self hv⟩, fun x hx y hy ↦ ?_⟩, fun C₁ C₂ hne ↦ ?_⟩
  · have hreach_v : ∀ z ∈ V(branchAt H C v), (branchAt H C v).VertReachable v z := by
      intro z hz; rw [branchAt_vertexSet, mem_componentOf_iff] at hz
      obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp hz
      let pB := liftWalkOfMemEdges (G₂ := branchAt H C v) p
        (by rw [branchAt_vertexSet, mem_componentOf_iff]; exact hz) fun e he ↦ by
          rw [branchAt_edgeSet]
          refine ⟨spanningSub_eq_of_subset Set.sdiff_subset ▸ p.mem_edgeSet_of_mem_edges he,
            fun w hwe ↦ ?_⟩
          rw [branchAt_vertexSet, mem_componentOf_iff]; exact reach_left_of_mem_edges' p he w hwe
      exact vertReachable_iff_exists_walk.mpr ⟨pB⟩
    exact (hreach_v x hx).symm.trans (hreach_v y hy)
  · simpa using hH.ncard_inter_vertexSet_le_one
      (fun h ↦ hne (BergeCycle.ofSubhypergraph_injective hsub h))

/-- For every `v ∈ C.vertexSet` in a linear `k`-cactus `H`, `branchAt H C v` is a linear `k`-cactus.
-/
theorem IsLinearKCactus.isLinearKCactus_branchAt (hH : IsLinearKCactus k H) {C : BergeCycle H}
    {v : V} (hv : v ∈ C.vertexSet) : IsLinearKCactus k (branchAt H C v) :=
  ⟨hH.isKCactus.isKCactus_branchAt hv, isLinear_def.mpr fun _ he₁ _ he₂ hne ↦
    (isLinear_def.mp hH.isLinear) ((branchAt_isSubhypergraph H C v).2 he₁)
      ((branchAt_isSubhypergraph H C v).2 he₂) hne⟩

/-- Size decomposition around a cycle `C` in a `k`-cactus `H`:
`H.size = C.length + ∑ v ∈ C.vertexSet, (branchAt H C v).size`. -/
theorem IsKCactus.size_eq_length_add_sum_branchAt_size (hH : IsKCactus k H) (C : BergeCycle H) :
    H.size = C.length + ∑ v ∈ (hH.finite_vertexSet.subset C.vertexSet_subset).toFinset,
      (branchAt H C v).size := by
  classical
  have hVCfin := hH.finite_vertexSet.subset C.vertexSet_subset
  let VC := hVCfin.toFinset
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hH.finite_vertexSet
  let ef : V → Finset (Set V) := fun v ↦ (hEfin.subset (branchAt_isSubhypergraph H C v).2).toFinset
  have hdisj : (VC : Set V).PairwiseDisjoint ef := fun u hu v hv hne ↦
    Finset.disjoint_left.mpr fun _ heu hev ↦ Set.disjoint_left.mp
      (hH.disjoint_branchAt_edgeSet (hVCfin.mem_toFinset.mp hu) (hVCfin.mem_toFinset.mp hv) hne)
      ((Set.Finite.mem_toFinset _).mp heu) ((Set.Finite.mem_toFinset _).mp hev)
  have hdisjC : Disjoint C.finite_edgeSet.toFinset (VC.biUnion ef) := by
    rw [Finset.disjoint_left]; intro e heC heB
    obtain ⟨v, -, hev⟩ := Finset.mem_biUnion.mp heB
    exact Set.disjoint_left.mp (disjoint_cycle_branchAt_edgeSet H C v)
      (C.finite_edgeSet.mem_toFinset.mp heC) ((Set.Finite.mem_toFinset _).mp hev)
  have hunion : hEfin.toFinset = C.finite_edgeSet.toFinset ∪ VC.biUnion ef := by
    ext e; simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_biUnion, VC, ef]
    rw [hH.edgeSet_eq_cycle_union_biUnion_branchAt C, Set.mem_union, Set.mem_iUnion₂]
    simp only [exists_prop]
  calc H.size = hEfin.toFinset.card := by
        rw [Hypergraph.size_def, Set.ncard_eq_toFinset_card _ hEfin]
    _ = C.finite_edgeSet.toFinset.card + (VC.biUnion ef).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisjC]
    _ = C.length + ∑ v ∈ VC, (ef v).card := by
        rw [BergeCycle.length_def, Set.ncard_eq_toFinset_card _ C.finite_edgeSet,
          Finset.card_biUnion hdisj]
    _ = C.length + ∑ v ∈ VC, (branchAt H C v).size := by
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Hypergraph.size_def, Set.ncard_eq_toFinset_card _
          (hEfin.subset (branchAt_isSubhypergraph H C v).2)]

/-- Cycle-count decomposition around a cycle `C` in a `k`-cactus `H`:
`cycleCount H = 1 + ∑ v ∈ C.vertexSet, cycleCount (branchAt H C v)`. -/
theorem IsKCactus.cycleCount_eq_one_add_sum_branchAt (hH : IsKCactus k H) (C : BergeCycle H) :
    cycleCount H = 1 + ∑ v ∈ (hH.finite_vertexSet.subset C.vertexSet_subset).toFinset,
      cycleCount (branchAt H C v) := by
  classical
  have hVCfin := hH.finite_vertexSet.subset C.vertexSet_subset
  let VC := hVCfin.toFinset
  have hAll : (Set.univ : Set (BergeCycle H)).Finite :=
    @Set.finite_univ _ (BergeCycle.finite hH.finite_vertexSet)
  let F : V → Finset (BergeCycle H) := fun v ↦
    (@Set.finite_univ _ (BergeCycle.finite
      (hH.finite_vertexSet.subset (branchAt_isSubhypergraph H C v).1))).toFinset.image
        (BergeCycle.ofSubhypergraph (branchAt_isSubhypergraph H C v))
  have hdisj : (VC : Set V).PairwiseDisjoint F := fun u hu v hv hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro D hDu hDv
    obtain ⟨Du, -, rfl⟩ := Finset.mem_image.mp hDu; obtain ⟨Dv, -, hEq⟩ := Finset.mem_image.mp hDv
    rcases Du.exists_eq_ofWalk with ⟨a, w, hw, rfl⟩
    cases w with
    | nil _ => simp at hw
    | cons e _ ha _ _ _ =>
      have haV : a ∈ V(branchAt H C u) := (BergeCycle.ofWalk _ hw).vertexSet_subset
        (Set.mem_sUnion_of_mem ha (by rw [BergeCycle.edgeSet_ofWalk]; simp))
      have haV' : a ∈ V(branchAt H C v) := Dv.vertexSet_subset (by
        have hV := congrArg BergeCycle.vertexSet hEq
        simp only [BergeCycle.ofSubhypergraph_vertexSet] at hV
        rw [hV]; exact Set.mem_sUnion_of_mem ha (by rw [BergeCycle.edgeSet_ofWalk]; simp))
      exact Set.disjoint_left.mp
        (hH.disjoint_branchAt_vertexSet (hVCfin.mem_toFinset.mp hu) (hVCfin.mem_toFinset.mp hv) hne)
        haV haV'
  have hnotC : C ∉ VC.biUnion F := by
    intro hmem; obtain ⟨v, -, hvF⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨Dv, -, hEq⟩ := Finset.mem_image.mp hvF
    have hed : Dv.edgeSet = C.edgeSet := congrArg BergeCycle.edgeSet hEq
    rcases C.exists_eq_ofWalk with ⟨_, w, hw, hCw⟩
    cases w with
    | nil _ => simp at hw
    | cons e _ _ _ _ _ =>
      have heC : e ∈ C.edgeSet := by rw [hCw, BergeCycle.edgeSet_ofWalk]; simp
      exact Set.disjoint_left.mp (disjoint_cycle_branchAt_edgeSet H C v) heC
        (Dv.edgeSet_subset (hed.symm ▸ heC))
  have hpart : hAll.toFinset = insert C (VC.biUnion F) := by
    ext D; simp only [Set.Finite.mem_toFinset, Set.mem_univ, true_iff, Finset.mem_insert,
      Finset.mem_biUnion]
    by_cases hDC : D = C
    · exact Or.inl hDC
    · right
      have hDE : D.edgeSet ⊆ E(H) \ C.edgeSet := fun e he ↦
        ⟨D.edgeSet_subset he, Set.disjoint_left.mp (hH.disjoint_edgeSet_of_ne hDC) he⟩
      rcases D.exists_eq_ofWalk with ⟨a, w, _, hDw⟩
      have haH : a ∈ V(H) := w.start_mem
      obtain ⟨v, hvC, hav⟩ := Set.mem_iUnion₂.mp ((hH.biUnion_branchAt_vertexSet C).symm ▸ haH)
      have hsub_v : D.edgeSet ⊆ E(branchAt H C v) := by
        intro e he; rw [branchAt_edgeSet]; refine ⟨hDE he, fun z hze ↦ ?_⟩
        rw [hDw, BergeCycle.edgeSet_ofWalk] at he
        let w' := liftWalkOfMemEdges (G₁ := H) (G₂ := H.spanningSub (E(H) \ C.edgeSet))
          w (by rw [spanningSub_vertexSet]; exact haH) fun g hg ↦
            mem_spanningSub_edgeSet_iff.mpr
              ⟨hDE (by rw [hDw, BergeCycle.edgeSet_ofWalk]; exact hg),
                w.mem_edgeSet_of_mem_edges hg⟩
        have hw'e : w'.edges = w.edges := liftWalkOfMemEdges_edges _ _ _
        have haz := reach_left_of_mem_edges' w' (hw'e.symm ▸ he) z hze
        rw [branchAt_vertexSet, mem_componentOf_iff] at hav ⊢
        exact hav.trans haz
      obtain ⟨Dv, hDv⟩ := liftCycleOfMemEdges (branchAt_isSubhypergraph H C v) hsub_v
      exact ⟨v, hVCfin.mem_toFinset.mpr hvC,
        Finset.mem_image.mpr ⟨Dv, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), hDv⟩⟩
  calc cycleCount H = hAll.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hAll, Set.ncard_univ, cycleCount_def]
    _ = 1 + (VC.biUnion F).card := by
        rw [hpart, Finset.card_insert_of_notMem hnotC, add_comm]
    _ = 1 + ∑ v ∈ VC, (F v).card := by rw [Finset.card_biUnion hdisj]
    _ = 1 + ∑ v ∈ VC, cycleCount (branchAt H C v) := by
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hFv := @Set.finite_univ _ (BergeCycle.finite
          (hH.finite_vertexSet.subset (branchAt_isSubhypergraph H C v).1))
        dsimp only [F]
        rw [Finset.card_image_of_injective _
          (BergeCycle.ofSubhypergraph_injective (branchAt_isSubhypergraph H C v)),
          ← Set.ncard_eq_toFinset_card _ hFv, Set.ncard_univ, cycleCount_def]

end CactusBranchDecomposition

end Papers.arxiv_2605_14882
