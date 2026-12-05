/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02845.Defs
public import Papers.arxiv_2609_02845.Multigraph
import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import PaperLib.Combinatorics.SimpleGraph.Brooks
import Mathlib.Combinatorics.Hall.Finite

/-!
# Parallel-Edge Elimination, Star Extensions, and the Bipartite Case for $B$-Colorings

Formalization of Section 3.1 (parallel edges and star extensions) and Section 3.2 (the bipartite
case and sharpness examples) of Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds,
stability, and a sharp gap for $B$-colorings* (`arXiv:2609.02845`).

## Main declarations

- **Parallel edges & star extensions**: `lem_parallel_edge`, `lem_parallel_edge_isBColorable`,
  `starEdgeSet`, `availableStarColors`, `lem_star_recoloring`, `lem_low_degree_star`,
  `lem_low_degree_star_of_delete_edge`, `lem_low_degree_star_isBColorable`,
  `lem_clean_extension`, `lem_clean_extension_isBColorable`.
- **The bipartite case & sharpness**: `thm_bipartite`, `completeBipartiteMinusEdge`,
  `rem_bipartite_sharp_completeBipartite`, `rem_bipartite_sharp_deleteEdge`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`:
- `\label{sec:star}` (lines 696--819): `lem:parallel-edge`, `lem:star-recoloring`,
  `lem:low-degree-star`, `lem:clean-extension`.
- `\label{sec:bipartite}` (lines 821--895): `thm:bipartite`, `rem:bipartite-sharp`.
-/

public section

open Finset SimpleGraph
open scoped Graph

namespace Papers.arxiv_2609_02845

/-! ### 1. Parallel Edges and Star Extensions -/

section ParallelEdge

variable {α β C : Type*}

private lemma card_filter_inc_eq_degree {G : Graph α β} [G.Loopless]
    [Fintype E(G)] (w : α) [DecidablePred fun f : E(G) ↦ G.Inc f.1 w] :
    (Finset.univ.filter fun f : E(G) ↦ G.Inc f.1 w).card = G.degree w := by
  classical
  let S : Finset E(G) := Finset.univ.filter fun f : E(G) ↦ G.Inc f.1 w
  have himg : ((S.image Subtype.val : Finset β) : Set β) = G.incidenceSet w := by
    ext e
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Subtype.exists, Graph.mem_incidenceSet, S]
    exact ⟨fun ⟨_, _, hinc, heq⟩ ↦ heq ▸ hinc, fun h ↦ ⟨e, h.edge_mem, h, rfl⟩⟩
  rw [← Finset.card_image_of_injective S Subtype.val_injective, ← Set.ncard_coe_finset,
    himg, ← Graph.incidenceCount_def, ← Graph.degree_eq_incidenceCount]

private lemma degree_deleteEdges_singleton {G : Graph α β} [G.Loopless] [Finite E(G)]
    {e : β} {w : α} (hw : G.Inc e w) : (G.deleteEdges {e}).degree w = G.degree w - 1 := by
  have h := G.degree_deleteEdges_add_ncard_inter {e} (G.finite_incidenceSet w)
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hw), G.loopSet_eq_empty w,
    Set.empty_inter, Set.ncard_empty, Set.ncard_singleton] at h
  omega

private lemma areOppositeInFourCycle_deleteEdges_of_parallel {G : Graph α β} {u v : α}
    {e e₀ : β} (he : G.IsLink e u v) (he₀ : G.IsLink e₀ u v) (hne : e ≠ e₀)
    {e₁ e₂ : E(G.deleteEdges {e})}
    (ho : Multigraph.AreOppositeInFourCycle G
      ⟨e₁.1, Graph.deleteEdges_le.edgeSet_mono e₁.2⟩
      ⟨e₂.1, Graph.deleteEdges_le.edgeSet_mono e₂.2⟩) :
    Multigraph.AreOppositeInFourCycle (G.deleteEdges {e}) e₁ e₂ := by
  classical
  rw [Multigraph.areOppositeInFourCycle_def] at ho ⊢
  obtain ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩ := ho
  rw [Multigraph.isFourCycle_iff] at hcyc
  rcases hcyc with ⟨h01, h02, h03, h12, h13, h23, hl₀, hl₁, hl₂, hl₃⟩
  have repl : ∀ {a b : α} {g : β}, G.IsLink g a b →
      (G.deleteEdges {e}).IsLink (if g = e then e₀ else g) a b := fun hg ↦ by
    split_ifs with hge
    · subst hge; rw [Graph.deleteEdges_isLink]
      exact ⟨(he.eq_and_eq_or_eq_and_eq hg).elim (fun ⟨rfl, rfl⟩ ↦ he₀)
        (fun ⟨rfl, rfl⟩ ↦ he₀.symm), hne.symm⟩
    · exact (Graph.deleteEdges_isLink ..).mpr ⟨hg, hge⟩
  exact ⟨v₀, v₁, v₂, v₃, if e₁' = e then e₀ else e₁', if e₃' = e then e₀ else e₃',
    Multigraph.isFourCycle_iff.mpr ⟨h01, h02, h03, h12, h13, h23,
      (Graph.deleteEdges_isLink ..).mpr ⟨hl₀, e₁.2.2⟩, repl hl₁,
      (Graph.deleteEdges_isLink ..).mpr ⟨hl₂, e₂.2.2⟩, repl hl₃⟩⟩

/-- **Parallel-edge elimination** (`lem:parallel-edge`): if `e` is one of at least two parallel
edges joining `u` and `v` in a loopless finite-edge multigraph `G` with `∀ w, G.degree w ≤ Δ`
(`3 ≤ Δ`), then any $B$-coloring of `G - e` with a palette of at least `Δ * (Δ - 1)` colors
extends to a $B$-coloring of `G` agreeing with it on `E(G - e)`. -/
theorem lem_parallel_edge {Δ : ℕ} (hΔ : 3 ≤ Δ) {G : Graph α β} [G.Loopless] [Finite E(G)]
    (hdeg : ∀ w, G.degree w ≤ Δ) {u v : α} {e e₀ : β} (he : G.IsLink e u v)
    (he₀ : G.IsLink e₀ u v) (hne : e ≠ e₀) [Fintype C] (hC : Δ * (Δ - 1) ≤ Fintype.card C)
    {φ : E(G.deleteEdges {e}) → C} (hφ : Multigraph.IsBColoring (G.deleteEdges {e}) φ) :
    ∃ φ' : E(G) → C, Multigraph.IsBColoring G φ' ∧
      ∀ f : E(G.deleteEdges {e}),
        φ' ⟨f.1, Graph.deleteEdges_le.edgeSet_mono f.2⟩ = φ f := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  let H := G.deleteEdges {e}
  have hHG : H ≤ G := Graph.deleteEdges_le
  have : Finite E(H) := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hHG.edgeSet_mono)
  have : Fintype E(H) := Fintype.ofFinite E(H)
  have : H.Loopless := Graph.Loopless.anti hHG
  let ι : E(H) → E(G) := Set.inclusion hHG.edgeSet_mono
  have hι_inj : Function.Injective ι := Set.inclusion_injective hHG.edgeSet_mono
  let eG : E(G) := ⟨e, he.edge_mem⟩
  let IuG : Finset E(G) := Finset.univ.filter fun f : E(G) ↦ G.Inc f.1 u
  let P : Finset E(G) := Finset.univ.filter fun f : E(G) ↦ G.IsLink f.1 u v
  have hPIu : P ⊆ IuG := fun f hf ↦ by
    rw [Finset.mem_filter] at hf ⊢; exact ⟨hf.1, hf.2.inc_left⟩
  have hP2 : 2 ≤ P.card := by
    calc 2 = ({eG, (⟨e₀, he₀.edge_mem⟩ : E(G))} : Finset E(G)).card :=
          (Finset.card_pair fun h ↦ hne (congrArg Subtype.val h)).symm
      _ ≤ P.card := Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩)⟩)
  have hP_le_u : P.card ≤ G.degree u :=
    (Finset.card_le_card hPIu).trans (card_filter_inc_eq_degree u).le
  let IuH : Finset E(H) := Finset.univ.filter fun f : E(H) ↦ H.Inc f.1 u
  let IvH : Finset E(H) := Finset.univ.filter fun f : E(H) ↦ H.Inc f.1 v
  let F_inc : Finset E(H) := IuH ∪ IvH
  have hIuH_card : IuH.card = G.degree u - 1 := by
    dsimp only [IuH]; rw [card_filter_inc_eq_degree u]
    exact degree_deleteEdges_singleton he.inc_left
  have hIvH_card : IvH.card = G.degree v - 1 := by
    dsimp only [IvH]; rw [card_filter_inc_eq_degree v]
    exact degree_deleteEdges_singleton he.inc_right
  have hIuvH_img : (IuH ∩ IvH).image ι = P.erase eG := by
    ext g; simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, H, Graph.deleteEdges_inc, Set.mem_singleton_iff, IuH, IvH, P, ι,
      eG]
    refine ⟨fun ⟨f, ⟨⟨hu, hne'⟩, ⟨hv, _⟩⟩, heq⟩ ↦ ?_, fun ⟨hne', hl⟩ ↦ ?_⟩
    · subst heq; obtain ⟨w, hfw⟩ := hu
      exact ⟨fun h ↦ hne' (congrArg Subtype.val h),
        (hv.eq_of_isLink_of_ne_left hfw he.ne.symm) ▸ hfw⟩
    · exact ⟨⟨g.1, g.2, fun h ↦ hne' (Subtype.ext h)⟩,
        ⟨⟨hl.inc_left, fun h ↦ hne' (Subtype.ext h)⟩,
          ⟨hl.inc_right, fun h ↦ hne' (Subtype.ext h)⟩⟩, rfl⟩
  have hIuvH_card : (IuH ∩ IvH).card = P.card - 1 := by
    have heG : eG ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    rw [← Finset.card_image_of_injective (IuH ∩ IvH) hι_inj, hIuvH_img,
      Finset.card_erase_of_mem heG]
  have hFinc_card : F_inc.card ≤ 2 * Δ - P.card - 1 := by
    have hcu := Finset.card_union_add_card_inter IuH IvH
    change F_inc.card + (IuH ∩ IvH).card = IuH.card + IvH.card at hcu
    have hdu := hdeg u; have hdv := hdeg v; omega
  let F_opp : Finset E(H) := Finset.univ.filter fun f : E(H) ↦
    Multigraph.AreOppositeInFourCycle G eG (ι f)
  let otherEnd (f : E(G)) : α := if hf : G.Inc f.1 u then hf.other else u
  let A : Finset α := (IuG \ P).image otherEnd
  have hA_card : A.card ≤ Δ - P.card := by
    calc A.card ≤ (IuG \ P).card := Finset.card_image_le
      _ = IuG.card - P.card := Finset.card_sdiff_of_subset hPIu
      _ = G.degree u - P.card := by dsimp only [IuG]; rw [card_filter_inc_eq_degree u]
      _ ≤ Δ - P.card := Nat.sub_le_sub_right (hdeg u) _
  let Ix_not_u (x : α) : Finset E(G) :=
    Finset.univ.filter fun g : E(G) ↦ G.Inc g.1 x ∧ ¬ G.IsLink g.1 x u
  have hIx_card : ∀ x ∈ A, (Ix_not_u x).card ≤ Δ - 1 := fun x hxA ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hxA
    have hfInc : G.Inc f.1 u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2
    have hlink_fx : G.IsLink f.1 (otherEnd f) u := by
      simp only [otherEnd, hfInc, ↓reduceDIte]; exact hfInc.isLink_other.symm
    let IxG : Finset E(G) := Finset.univ.filter fun g : E(G) ↦ G.Inc g.1 (otherEnd f)
    have hsub : Ix_not_u (otherEnd f) ⊆ IxG.erase f := fun g hg ↦ by
      rw [Finset.mem_filter] at hg
      exact Finset.mem_erase.mpr ⟨fun hgf ↦ hg.2.2 (hgf ▸ hlink_fx),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2.1⟩⟩
    calc (Ix_not_u (otherEnd f)).card ≤ (IxG.erase f).card := Finset.card_le_card hsub
      _ = IxG.card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlink_fx.inc_left⟩)
      _ = G.degree (otherEnd f) - 1 := by dsimp only [IxG]; rw [card_filter_inc_eq_degree]
      _ ≤ Δ - 1 := Nat.sub_le_sub_right (hdeg _) 1
  have hFopp_sub : F_opp.image ι ⊆ A.biUnion Ix_not_u := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    have ho := (Finset.mem_filter.mp hf).2
    rw [Multigraph.areOppositeInFourCycle_def] at ho
    obtain ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩ := ho
    rw [Multigraph.isFourCycle_iff] at hcyc
    rcases hcyc with ⟨_, h02, _, _, h13, _, hl₀, hl₁, hl₂, hl₃⟩
    have mem_A : ∀ {g₀ : β} {x : α}, G.IsLink g₀ u x → x ≠ v → x ∈ A := fun {g₀ _} hgx hxv ↦
      Finset.mem_image.mpr ⟨⟨g₀, hgx.edge_mem⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx.inc_left⟩,
         fun hp ↦ hxv ((Finset.mem_filter.mp hp).2.right_unique hgx).symm⟩,
        by simp only [otherEnd, hgx.inc_left, ↓reduceDIte]
           exact hgx.inc_left.isLink_other.right_unique hgx⟩
    rcases he.eq_and_eq_or_eq_and_eq hl₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_biUnion.mpr ⟨v₃, mem_A hl₃.symm h13.symm, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hl₂.inc_right, fun hl ↦ h02 (hl.right_unique hl₂.symm)⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨v₂, mem_A hl₁ h02.symm, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hl₂.inc_left, fun hl ↦ h13 (hl.right_unique hl₂)⟩⟩
  have hFopp_card : F_opp.card ≤ (Δ - P.card) * (Δ - 1) := by
    calc F_opp.card = (F_opp.image ι).card := (Finset.card_image_of_injective _ hι_inj).symm
      _ ≤ (A.biUnion Ix_not_u).card := Finset.card_le_card hFopp_sub
      _ ≤ ∑ x ∈ A, (Ix_not_u x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ A, (Δ - 1) := Finset.sum_le_sum hIx_card
      _ = A.card * (Δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ - P.card) * (Δ - 1) := Nat.mul_le_mul_right _ hA_card
  have hF_lt : ((F_inc ∪ F_opp).image φ).card < (Finset.univ : Finset C).card := by
    have hPΔ : P.card ≤ Δ := hP_le_u.trans (hdeg u)
    have hmul_le : (Δ - P.card) * (Δ - 1) ≤ (Δ - 2) * (Δ - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hid1 : (Δ - 2) * (Δ - 1) + (Δ - 1) = (Δ - 1) * (Δ - 1) := by
      rw [← Nat.succ_mul, show (Δ - 2).succ = Δ - 1 by omega]
    have hid2 : (Δ - 1) * (Δ - 1) + (Δ - 1) = Δ * (Δ - 1) := by
      rw [← Nat.succ_mul, show (Δ - 1).succ = Δ by omega]
    have hcard_le : ((F_inc ∪ F_opp).image φ).card ≤ F_inc.card + F_opp.card :=
      Finset.card_image_le.trans (Finset.card_union_le _ _)
    rw [Finset.card_univ]; omega
  obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hF_lt
  let φ' : E(G) → C := fun f ↦ if hf : f.1 = e then α₀ else φ ⟨f.1, f.2, hf⟩
  have hφ'_agree : ∀ f : E(H), φ' (ι f) = φ f := fun f ↦
    dite_eq_right_of_eq_false (eq_false f.2.2)
  refine ⟨φ', Multigraph.isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj ↦ ?_,
    hφ'_agree⟩
  rw [Multigraph.bConflictGraph_adj] at hadj
  have hne₁₂ : e₁ ≠ e₂ := hadj.elim (fun hl ↦ hl.ne) Multigraph.areOppositeInFourCycle_ne
  have forb_of_adj : ∀ {f : E(H)} {e' : E(G)}, e'.1 = e →
      (G.lineGraph.Adj e' (ι f) ∨ Multigraph.AreOppositeInFourCycle G e' (ι f)) →
      f ∈ F_inc ∪ F_opp := fun {f e'} he' h ↦ by
    rcases h with hl | ho
    · obtain ⟨_, w, hw₁, hw₂⟩ := Graph.lineGraph_adj.mp hl
      have hw : H.Inc f.1 u ∨ H.Inc f.1 v :=
        (he'.symm ▸ hw₁ : G.Inc e w).eq_or_eq_of_isLink he |>.elim
          (fun h ↦ Or.inl ((Graph.deleteEdges_inc ..).mpr ⟨h ▸ hw₂, f.2.2⟩))
          (fun h ↦ Or.inr ((Graph.deleteEdges_inc ..).mpr ⟨h ▸ hw₂, f.2.2⟩))
      exact Finset.mem_union_left _ (hw.elim
        (fun hu ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
        (fun hv ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)))
    · have he'_eq : e' = eG := Subtype.ext he'
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'_eq ▸ ho⟩)
  by_cases h₁ : e₁.1 = e <;> by_cases h₂ : e₂.1 = e
  · exact absurd (Subtype.ext (h₁.trans h₂.symm)) hne₁₂
  · let f₂ : E(H) := ⟨e₂.1, e₂.2, h₂⟩; intro heq
    have hφe : α₀ = φ f₂ := by simpa [φ', h₁, h₂] using heq
    exact hα₀ (hφe ▸ Finset.mem_image_of_mem φ (forb_of_adj h₁ hadj))
  · let f₁ : E(H) := ⟨e₁.1, e₁.2, h₁⟩; intro heq
    have hφe : φ f₁ = α₀ := by simpa [φ', h₁, h₂] using heq
    exact hα₀ (hφe ▸ Finset.mem_image_of_mem φ (forb_of_adj h₂ (hadj.elim
      (fun hl ↦ Or.inl hl.symm) (fun ho ↦ Or.inr (Multigraph.areOppositeInFourCycle_symm ho)))))
  · let f₁ : E(H) := ⟨e₁.1, e₁.2, h₁⟩; let f₂ : E(H) := ⟨e₂.1, e₂.2, h₂⟩
    have hdiff : φ f₁ ≠ φ f₂ := by
      rcases hadj with hl | ho
      · obtain ⟨hne', w, hw₁, hw₂⟩ := Graph.lineGraph_adj.mp hl
        exact hφ.inc_ne (fun h ↦ hne' (Subtype.ext (congrArg (Subtype.val : E(H) → β) h)))
          ((Graph.deleteEdges_inc ..).mpr ⟨hw₁, h₁⟩) ((Graph.deleteEdges_inc ..).mpr ⟨hw₂, h₂⟩)
      · exact hφ.opposite_ne (areOppositeInFourCycle_deleteEdges_of_parallel he he₀ hne ho)
    simpa [φ', h₁, h₂] using hdiff

/-- Corollary of `lem_parallel_edge`: deleting one of at least two parallel edges preserves
`Δ * (Δ - 1)`-$B$-colorability back to `G`. -/
theorem lem_parallel_edge_isBColorable {Δ : ℕ} (hΔ : 3 ≤ Δ) {G : Graph α β} [G.Loopless]
    [Finite E(G)] (hdeg : ∀ w, G.degree w ≤ Δ) {u v : α} {e e₀ : β} (he : G.IsLink e u v)
    (he₀ : G.IsLink e₀ u v) (hne : e ≠ e₀)
    (hcol : Multigraph.IsBColorable (G.deleteEdges {e}) (Δ * (Δ - 1))) :
    Multigraph.IsBColorable G (Δ * (Δ - 1)) := by
  rw [Multigraph.isBColorable_def] at hcol ⊢
  obtain ⟨φ, hφ⟩ := hcol
  obtain ⟨φ', hφ', _⟩ := lem_parallel_edge hΔ hdeg he he₀ hne (Fintype.card_fin _).ge hφ
  exact ⟨φ', hφ'⟩

end ParallelEdge

section StarExtensions

variable {V C : Type*}

/-- The set $S_u = \{ux : x \in N_G(u)\}$ of edges of `G` incident with vertex `u`. -/
def starEdgeSet (G : SimpleGraph V) (u : V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ u ∈ e}

/-- Definitional expansion of `starEdgeSet`. -/
theorem starEdgeSet_def (G : SimpleGraph V) (u : V) :
    starEdgeSet G u = {e | e ∈ G.edgeSet ∧ u ∈ e} := (rfl)

@[simp, grind =]
theorem mem_starEdgeSet_iff {G : SimpleGraph V} {u : V} {e : Sym2 V} :
    e ∈ starEdgeSet G u ↔ e ∈ G.edgeSet ∧ u ∈ e := Iff.rfl

/-- The set $L_x \subseteq C$ of colors not appearing on any old conflict edge (in `G - S_u`)
for the star edge `s(u, x)`. -/
def availableStarColors (G : SimpleGraph V) (u : V)
    (φ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C) (x : V) : Set C :=
  {α | ∀ (hux : G.Adj u x) (f : (G.deleteEdges (starEdgeSet G u)).edgeSet),
    (bConflictGraph G).Adj ⟨s(u, x), hux⟩ ⟨f.1, edgeSet_mono (deleteEdges_le _) f.2⟩ →
      φ f ≠ α}

/-- Definitional expansion of `availableStarColors`. -/
theorem availableStarColors_def (G : SimpleGraph V) (u : V)
    (φ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C) (x : V) :
    availableStarColors G u φ x =
      {α | ∀ (hux : G.Adj u x) (f : (G.deleteEdges (starEdgeSet G u)).edgeSet),
        (bConflictGraph G).Adj ⟨s(u, x), hux⟩ ⟨f.1, edgeSet_mono (deleteEdges_le _) f.2⟩ →
          φ f ≠ α} := (rfl)

@[simp]
theorem mem_availableStarColors_iff {G : SimpleGraph V} {u : V}
    {φ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C} {x : V} {α : C} :
    α ∈ availableStarColors G u φ x ↔
      ∀ (hux : G.Adj u x) (f : (G.deleteEdges (starEdgeSet G u)).edgeSet),
        (bConflictGraph G).Adj ⟨s(u, x), hux⟩ ⟨f.1, edgeSet_mono (deleteEdges_le _) f.2⟩ →
          φ f ≠ α := Iff.rfl

/-- **Star recoloring lemma** (`lem:star-recoloring`): if `φ` is a $B$-coloring of `G - S_u`
and the available color sets `{L_x : x ∈ N_G(u)}` admit a system of distinct representatives
`γ`, then `φ` extends to a $B$-coloring of `G` agreeing with `φ` outside `S_u`. -/
theorem lem_star_recoloring {G : SimpleGraph V} {u : V}
    {φ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C}
    (hφ : IsBColoring (G.deleteEdges (starEdgeSet G u)) φ) (γ : G.neighborSet u → C)
    (hγ_inj : Function.Injective γ)
    (hγ_mem : ∀ x : G.neighborSet u, γ x ∈ availableStarColors G u φ x.1) :
    ∃ φ' : G.edgeSet → C, IsBColoring G φ' ∧
      ∀ e : (G.deleteEdges (starEdgeSet G u)).edgeSet,
        φ' ⟨e.1, edgeSet_mono (deleteEdges_le _) e.2⟩ = φ e := by
  classical
  let H := G.deleteEdges (starEdgeSet G u)
  have star_adj : ∀ {e : G.edgeSet}, u ∈ e.1 → ∃ x : G.neighborSet u, e.1 = s(u, x.1) := by
    intro e hue; obtain ⟨x, hxe⟩ := Sym2.mem_iff_exists.mp hue
    exact ⟨⟨x, (G.mem_edgeSet).mp (hxe ▸ e.2)⟩, hxe⟩
  have memH : ∀ {e : G.edgeSet}, u ∉ e.1 → e.1 ∈ H.edgeSet := fun {e} hu ↦ by
    rw [edgeSet_deleteEdges]; exact ⟨e.2, fun ⟨_, h⟩ ↦ hu h⟩
  let φ' : G.edgeSet → C := fun e ↦
    if hu : u ∈ e.1 then γ (Classical.choose (star_adj hu)) else φ ⟨e.1, memH hu⟩
  have hφ'_star : ∀ {x : V} (hux : G.Adj u x), φ' ⟨s(u, x), hux⟩ = γ ⟨x, hux⟩ :=
    fun {x} hux ↦ by
      have hu : u ∈ s(u, x) := Sym2.mem_mk_left u x
      simp only [φ', hu, ↓reduceDIte]
      congr 1
      rcases Sym2.eq_iff.mp (Classical.choose_spec (star_adj (e := ⟨s(u, x), hux⟩) hu)) with
        ⟨_, hxv⟩ | ⟨_, hxu⟩
      · exact Subtype.ext hxv.symm
      · exact absurd hxu hux.ne'
  have hφ'_old : ∀ e : H.edgeSet, φ' ⟨e.1, edgeSet_mono (deleteEdges_le _) e.2⟩ = φ e := fun e ↦ by
    have hu : u ∉ e.1 := fun h ↦
      ((edgeSet_deleteEdges (G := G) _).subset e.2).2 ⟨edgeSet_mono (deleteEdges_le _) e.2, h⟩
    simp only [φ', hu, ↓reduceDIte]; rfl
  refine ⟨φ', isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj ↦ ?_, hφ'_old⟩
  rw [bConflictGraph_adj] at hadj
  have hne₁₂ : e₁ ≠ e₂ := hadj.elim (fun hl ↦ hl.ne) areOppositeInFourCycle_ne
  by_cases hu₁ : u ∈ e₁.1 <;> by_cases hu₂ : u ∈ e₂.1
  · obtain ⟨x₁, hx₁⟩ := star_adj hu₁; obtain ⟨x₂, hx₂⟩ := star_adj hu₂
    have he₁' : e₁ = ⟨s(u, x₁.1), x₁.2⟩ := Subtype.ext hx₁
    have he₂' : e₂ = ⟨s(u, x₂.1), x₂.2⟩ := Subtype.ext hx₂
    rw [he₁', he₂', hφ'_star x₁.2, hφ'_star x₂.2]
    exact hγ_inj.ne fun h ↦ hne₁₂ (Subtype.ext (by rw [hx₁, hx₂, congrArg Subtype.val h]))
  · obtain ⟨x₁, hx₁⟩ := star_adj hu₁
    have he₁' : e₁ = ⟨s(u, x₁.1), x₁.2⟩ := Subtype.ext hx₁
    let f₂ : H.edgeSet := ⟨e₂.1, memH hu₂⟩
    rw [he₁', hφ'_star x₁.2, show φ' e₂ = φ f₂ from hφ'_old f₂]
    exact (mem_availableStarColors_iff.mp (hγ_mem x₁) x₁.2 f₂
      (by simpa [he₁', f₂] using bConflictGraph_adj.mpr hadj)).symm
  · obtain ⟨x₂, hx₂⟩ := star_adj hu₂
    have he₂' : e₂ = ⟨s(u, x₂.1), x₂.2⟩ := Subtype.ext hx₂
    let f₁ : H.edgeSet := ⟨e₁.1, memH hu₁⟩
    rw [he₂', hφ'_star x₂.2, show φ' e₁ = φ f₁ from hφ'_old f₁]
    exact mem_availableStarColors_iff.mp (hγ_mem x₂) x₂.2 f₁
      (by simpa [he₂', f₁] using bConflictGraph_adj.mpr (hadj.elim (fun hl ↦ Or.inl hl.symm)
        (fun ho ↦ Or.inr (areOppositeInFourCycle_symm ho))))
  · let f₁ : H.edgeSet := ⟨e₁.1, memH hu₁⟩; let f₂ : H.edgeSet := ⟨e₂.1, memH hu₂⟩
    rw [show φ' e₁ = φ f₁ from hφ'_old f₁, show φ' e₂ = φ f₂ from hφ'_old f₂]
    refine isBColoring_iff_forall_bConflictGraph.mp hφ f₁ f₂ (bConflictGraph_adj.mpr ?_)
    rcases hadj with hl | ho
    · obtain ⟨hne', w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hl
      exact Or.inl (lineGraph_adj_iff_exists.mpr
        ⟨fun h ↦ hne' (Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 V) h)), w, hw₁, hw₂⟩)
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, h₁, h₂, h₃, h₄⟩ :=
        areOppositeInFourCycle_iff.mp ho
      have hnotu : ∀ z ∈ ({a, b, c, d} : Set V), z ≠ u := fun z hz hzu ↦ by
        subst hzu; rcases hz with rfl | rfl | rfl | rfl
        · exact hu₁ (he₁ ▸ Sym2.mem_mk_left _ _)
        · exact hu₁ (he₁ ▸ Sym2.mem_mk_right _ _)
        · exact hu₂ (he₂ ▸ Sym2.mem_mk_left _ _)
        · exact hu₂ (he₂ ▸ Sym2.mem_mk_right _ _)
      have hH_adj : ∀ {p q : V}, p ≠ u → q ≠ u → G.Adj p q → H.Adj p q := fun hp hq hpq ↦
        deleteEdges_adj.mpr ⟨hpq, fun hmem ↦
          (Sym2.mem_iff.mp hmem.2).elim (fun h ↦ hp h.symm) (fun h ↦ hq h.symm)⟩
      exact Or.inr (areOppositeInFourCycle_iff.mpr ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
        he₁, he₂, hH_adj (hnotu a (by simp)) (hnotu b (by simp)) h₁,
        hH_adj (hnotu b (by simp)) (hnotu c (by simp)) h₂,
        hH_adj (hnotu c (by simp)) (hnotu d (by simp)) h₃,
        hH_adj (hnotu d (by simp)) (hnotu a (by simp)) h₄⟩)

private lemma card_availableStarColors_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} [Fintype C] (φ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C)
    {x : V} (hux : G.Adj u x) (L : Finset C)
    (hL : ∀ α, α ∈ L ↔ α ∈ availableStarColors G u φ x) :
    Fintype.card C - ((G.degree x - 1) + oppositeCount G u x) ≤ L.card := by
  classical
  let H := G.deleteEdges (starEdgeSet G u)
  let ι : H.edgeSet → G.edgeSet := fun f ↦ ⟨f.1, edgeSet_mono (deleteEdges_le _) f.2⟩
  let oldConfs : Finset H.edgeSet :=
    Finset.univ.filter fun f : H.edgeSet ↦ (bConflictGraph G).Adj ⟨s(u, x), hux⟩ (ι f)
  let incXOther : Finset G.edgeSet :=
    Finset.univ.filter fun g : G.edgeSet ↦ x ∈ g.1 ∧ g.1 ≠ s(u, x)
  have hincX_card : incXOther.card ≤ G.degree x - 1 := by
    let gOf : ((G.neighborFinset x).erase u) → G.edgeSet := fun a ↦
      ⟨s(x, a.1), (mem_neighborFinset G x a.1).mp (Finset.mem_of_mem_erase a.2)⟩
    have hsub : incXOther ⊆ ((G.neighborFinset x).erase u).attach.image gOf := fun g hg ↦ by
      obtain ⟨_, hxg, hne⟩ := Finset.mem_filter.mp hg
      obtain ⟨a, hga⟩ := Sym2.mem_iff_exists.mp hxg
      have hau : a ≠ u := fun h ↦ hne (by rw [hga, h, Sym2.eq_swap])
      exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_erase.mpr
        ⟨hau, (mem_neighborFinset G x a).mpr ((G.mem_edgeSet).mp (hga ▸ g.2))⟩⟩,
        Finset.mem_attach _ _, Subtype.ext hga.symm⟩
    calc incXOther.card ≤ (((G.neighborFinset x).erase u).attach.image gOf).card :=
          Finset.card_le_card hsub
      _ ≤ ((G.neighborFinset x).erase u).attach.card := Finset.card_image_le
      _ = ((G.neighborFinset x).erase u).card := Finset.card_attach
      _ = G.degree x - 1 := by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset G x u).mpr hux.symm),
            card_neighborFinset_eq_degree]
  have hold_sub : oldConfs.image ι ⊆ incXOther ∪ oppositeEdgesFinset G u x := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    rcases bConflictGraph_adj.mp (Finset.mem_filter.mp hf).2 with hl | ho
    · obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hl
      have hnu : u ∉ f.1 := fun h ↦
        ((edgeSet_deleteEdges (G := G) _).subset f.2).2 ⟨edgeSet_mono (deleteEdges_le _) f.2, h⟩
      have hwx : w = x := (Sym2.mem_iff.mp hw₁).resolve_left (fun hwu ↦ hnu (hwu ▸ hw₂))
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hwx ▸ hw₂, fun h ↦ hne (Subtype.ext h.symm)⟩)
    · exact Finset.mem_union_right _
        ((areOppositeInFourCycle_iff_mem_oppositeEdgesFinset hux _).mp ho)
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h)
  have hold_card : oldConfs.card ≤ (G.degree x - 1) + oppositeCount G u x := by
    calc oldConfs.card = (oldConfs.image ι).card :=
          (Finset.card_image_of_injective oldConfs hι_inj).symm
      _ ≤ (incXOther ∪ oppositeEdgesFinset G u x).card := Finset.card_le_card hold_sub
      _ ≤ incXOther.card + (oppositeEdgesFinset G u x).card := Finset.card_union_le _ _
      _ ≤ (G.degree x - 1) + oppositeCount G u x :=
        Nat.add_le_add hincX_card (oppositeCount_def G u x).ge
  have hL_sub : Finset.univ \ oldConfs.image φ ⊆ L := by
    intro α hα; rw [hL, mem_availableStarColors_iff]
    intro _ f hadj heq
    exact (Finset.mem_sdiff.mp hα).2
      (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, heq⟩)
  calc Fintype.card C - ((G.degree x - 1) + oppositeCount G u x)
      ≤ Fintype.card C - (oldConfs.image φ).card :=
        Nat.sub_le_sub_left (Finset.card_image_le.trans hold_card) _
    _ = (Finset.univ \ oldConfs.image φ).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    _ ≤ L.card := Finset.card_le_card hL_sub

private lemma star_recoloring_of_hall {G : SimpleGraph V} {u : V} [Finite (G.neighborSet u)]
    {φ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C}
    (hφ : IsBColoring (G.deleteEdges (starEdgeSet G u)) φ) (L : G.neighborSet u → Finset C)
    (hL : ∀ x α, α ∈ L x → α ∈ availableStarColors G u φ x.1)
    (hhall : ∀ S : Finset (G.neighborSet u), S.Nonempty → ∃ x ∈ S, S.card ≤ (L x).card) :
    ∃ φ' : G.edgeSet → C, IsBColoring G φ' ∧
      ∀ e : (G.deleteEdges (starEdgeSet G u)).edgeSet,
        φ' ⟨e.1, edgeSet_mono (deleteEdges_le _) e.2⟩ = φ e := by
  classical
  have : Fintype (G.neighborSet u) := Fintype.ofFinite _
  have hc : ∀ S : Finset (G.neighborSet u), S.card ≤ (S.biUnion L).card := fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨x, hx, hcard⟩ := hhall S hne
      exact hcard.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem L hx))
  obtain ⟨γ, hγ_inj, hγ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hc
  exact lem_star_recoloring hφ γ hγ_inj fun x ↦ hL x (γ x) (hγ_mem x)

/-- **Low-degree star extension** (`lem:low-degree-star`, part 1): if `G` is a simple graph with
`∀ w, G.degree w ≤ Δ` (`3 ≤ Δ`), `G.degree u ≤ Δ - 1`, and `Fintype.card C ≥ Δ * (Δ - 1)`, then
every $B$-coloring of `G - S_u` extends to a $B$-coloring of `G`. -/
theorem lem_low_degree_star {Δ : ℕ} (hΔ : 3 ≤ Δ) [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w, G.degree w ≤ Δ) {u : V} (hu : G.degree u ≤ Δ - 1)
    [Fintype C] (hC : Δ * (Δ - 1) ≤ Fintype.card C)
    {φ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C}
    (hφ : IsBColoring (G.deleteEdges (starEdgeSet G u)) φ) :
    ∃ φ' : G.edgeSet → C, IsBColoring G φ' ∧
      ∀ e : (G.deleteEdges (starEdgeSet G u)).edgeSet,
        φ' ⟨e.1, edgeSet_mono (deleteEdges_le _) e.2⟩ = φ e := by
  classical
  let L : G.neighborSet u → Finset C := fun x ↦
    Finset.univ.filter (· ∈ availableStarColors G u φ x.1)
  refine star_recoloring_of_hall hφ L (fun x α hα ↦ (Finset.mem_filter.mp hα).2) fun S ⟨x, _⟩ ↦
    ⟨x, ‹x ∈ S›, (Finset.card_le_univ S).trans ?_⟩
  rw [Fintype.card_congr (Equiv.refl _), card_neighborSet_eq_degree]
  have hge := card_availableStarColors_ge φ x.2 (L x) (fun α ↦ by simp [L])
  have hsum : (G.degree x.1 - 1) + oppositeCount G u x.1 ≤ G.degree u * (Δ - 1) := by
    have hmul := Nat.mul_le_mul_left (G.degree u - 1) (Nat.sub_le_sub_right (hdeg x.1) 1)
    calc (G.degree x.1 - 1) + oppositeCount G u x.1
        ≤ (Δ - 1) + (G.degree u - 1) * (Δ - 1) :=
          Nat.add_le_add (Nat.sub_le_sub_right (hdeg x.1) 1) ((oppositeCount_le_mul x.2).trans hmul)
      _ = G.degree u * (Δ - 1) := by
          rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel x.2.degree_pos_left]
  have harith : G.degree u ≤ Δ * (Δ - 1) - G.degree u * (Δ - 1) := by
    rw [← Nat.mul_sub_right_distrib]
    exact hu.trans ((one_mul (Δ - 1)).symm.le.trans (Nat.mul_le_mul_right _ (by omega)))
  exact harith.trans (((Nat.sub_le_sub_left hsum _).trans (Nat.sub_le_sub_right hC _)).trans hge)

/-- **Low-degree star extension** (`lem:low-degree-star`, part 2): starting from a $B$-coloring
`φ` of `G - uv` (`G.degree u ≤ Δ - 1`), uncoloring `S_u \ {uv}` and recoloring `S_u` yields a
$B$-coloring of `G` agreeing with `φ` outside `S_u`. -/
theorem lem_low_degree_star_of_delete_edge {Δ : ℕ} (hΔ : 3 ≤ Δ) [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w, G.degree w ≤ Δ) {u v : V} (hu : G.degree u ≤ Δ - 1)
    (huv : G.Adj u v) [Fintype C] (hC : Δ * (Δ - 1) ≤ Fintype.card C)
    {φ : (G.deleteEdges {s(u, v)}).edgeSet → C}
    (hφ : IsBColoring (G.deleteEdges {s(u, v)}) φ) :
    ∃ φ' : G.edgeSet → C, IsBColoring G φ' ∧
      ∀ e : (G.deleteEdges (starEdgeSet G u)).edgeSet,
        φ' ⟨e.1, edgeSet_mono (deleteEdges_le _) e.2⟩ =
          φ ⟨e.1, edgeSet_mono (deleteEdges_anti (Set.singleton_subset_iff.mpr
            (mem_starEdgeSet_iff.mpr ⟨huv, Sym2.mem_mk_left u v⟩))) e.2⟩ :=
  lem_low_degree_star hΔ hdeg hu hC (hφ.of_le (deleteEdges_anti (Set.singleton_subset_iff.mpr
    (mem_starEdgeSet_iff.mpr ⟨huv, Sym2.mem_mk_left u v⟩))))

/-- `IsBColorable` form of `lem_low_degree_star_of_delete_edge`. -/
theorem lem_low_degree_star_isBColorable {Δ : ℕ} (hΔ : 3 ≤ Δ) [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w, G.degree w ≤ Δ) {u v : V} (hu : G.degree u ≤ Δ - 1)
    (huv : G.Adj u v) (hcol : IsBColorable (G.deleteEdges {s(u, v)}) (Δ * (Δ - 1))) :
    IsBColorable G (Δ * (Δ - 1)) := by
  rw [isBColorable_def] at hcol ⊢
  obtain ⟨φ, hφ⟩ := hcol
  obtain ⟨φ', hφ', _⟩ :=
    lem_low_degree_star_of_delete_edge hΔ hdeg hu huv (Fintype.card_fin _).ge hφ
  exact ⟨φ', hφ'⟩

/-- **Clean star extension** (`lem:clean-extension`): in a `Δ`-regular simple graph (`3 ≤ Δ`),
if `uv ∈ E(G)` satisfies `D(uv) ≥ Δ` and `D(ux) ≥ Δ - 1` for every `x ∈ N_G(u) \ {v}`, then
any $B$-coloring of `G - uv` yields a $B$-coloring of `G` agreeing with it outside `S_u`. -/
theorem lem_clean_extension {Δ : ℕ} (hΔ : 3 ≤ Δ) [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree Δ) {u v : V} (huv : G.Adj u v)
    (hDv : Δ ≤ edgeDeficit G Δ u v)
    (hDx : ∀ x ∈ G.neighborFinset u \ {v}, Δ - 1 ≤ edgeDeficit G Δ u x)
    [Fintype C] (hC : Δ * (Δ - 1) ≤ Fintype.card C)
    {φ : (G.deleteEdges {s(u, v)}).edgeSet → C}
    (hφ : IsBColoring (G.deleteEdges {s(u, v)}) φ) :
    ∃ φ' : G.edgeSet → C, IsBColoring G φ' ∧
      ∀ e : (G.deleteEdges (starEdgeSet G u)).edgeSet,
        φ' ⟨e.1, edgeSet_mono (deleteEdges_le _) e.2⟩ =
          φ ⟨e.1, edgeSet_mono (deleteEdges_anti (Set.singleton_subset_iff.mpr
            (mem_starEdgeSet_iff.mpr ⟨huv, Sym2.mem_mk_left u v⟩))) e.2⟩ := by
  classical
  have hle : G.deleteEdges (starEdgeSet G u) ≤ G.deleteEdges {s(u, v)} :=
    deleteEdges_anti (Set.singleton_subset_iff.mpr
      (mem_starEdgeSet_iff.mpr ⟨huv, Sym2.mem_mk_left u v⟩))
  let φ₀ : (G.deleteEdges (starEdgeSet G u)).edgeSet → C :=
    fun e ↦ φ ⟨e.1, edgeSet_mono hle e.2⟩
  let L : G.neighborSet u → Finset C := fun x ↦
    Finset.univ.filter (· ∈ availableStarColors G u φ₀ x.1)
  have hcard_D : ∀ x : G.neighborSet u, edgeDeficit G Δ u x.1 ≤ (L x).card := fun x ↦ by
    have hge := card_availableStarColors_ge φ₀ x.2 (L x) (fun α ↦ by simp [L])
    have hsum := oppositeCount_add_edgeDeficit x.2 (fun w ↦ (hreg w).le)
    have hmul : Δ * (Δ - 1) = (Δ - 1) ^ 2 + (Δ - 1) := by
      rw [sq, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have harith : edgeDeficit G Δ u x.1 ≤ Δ * (Δ - 1) - ((Δ - 1) + oppositeCount G u x.1) := by
      omega
    exact harith.trans ((Nat.sub_le_sub_right hC _).trans (by simpa [hreg x.1] using hge))
  refine star_recoloring_of_hall (hφ.of_le hle) L (fun x α hα ↦ (Finset.mem_filter.mp hα).2)
    fun S ⟨x, hx⟩ ↦ ?_
  have ht : Fintype.card (G.neighborSet u) = Δ := by rw [card_neighborSet_eq_degree, hreg u]
  by_cases hv : (⟨v, huv⟩ : G.neighborSet u) ∈ S
  · exact ⟨⟨v, huv⟩, hv, (Finset.card_le_univ S).trans (ht.trans_le (hDv.trans (hcard_D ⟨v, huv⟩)))⟩
  · have hSsub : S ⊆ Finset.univ.erase ⟨v, huv⟩ := fun y hy ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ hy), Finset.mem_univ _⟩
    have hxv : x.1 ≠ v := fun h ↦ hv ((Subtype.ext h : x = ⟨v, huv⟩) ▸ hx)
    have hxmem : x.1 ∈ G.neighborFinset u \ {v} := Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G u x.1).mpr x.2, Finset.notMem_singleton.mpr hxv⟩
    refine ⟨x, hx, (Finset.card_le_card hSsub).trans ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ht]
    exact (hDx x.1 hxmem).trans (hcard_D x)

/-- `IsBColorable` form of `lem_clean_extension`. -/
theorem lem_clean_extension_isBColorable {Δ : ℕ} (hΔ : 3 ≤ Δ) [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree Δ) {u v : V}
    (huv : G.Adj u v) (hDv : Δ ≤ edgeDeficit G Δ u v)
    (hDx : ∀ x ∈ G.neighborFinset u \ {v}, Δ - 1 ≤ edgeDeficit G Δ u x)
    (hcol : IsBColorable (G.deleteEdges {s(u, v)}) (Δ * (Δ - 1))) :
    IsBColorable G (Δ * (Δ - 1)) := by
  rw [isBColorable_def] at hcol ⊢
  obtain ⟨φ, hφ⟩ := hcol
  obtain ⟨φ', hφ', _⟩ :=
    lem_clean_extension hΔ hreg huv hDv hDx (Fintype.card_fin _).ge hφ
  exact ⟨φ', hφ'⟩

end StarExtensions

/-! ### 2. The Bipartite Case -/

section BipartiteCase

private lemma exists_unique_bipartite_endpoints {V : Type*} {G : SimpleGraph V} {L R : Set V}
    (hLR : G.IsBipartiteWith L R) (e : G.edgeSet) :
    ∃ x ∈ L, ∃ y ∈ R, (e : Sym2 V) = s(x, y) := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  rcases hLR.mem_of_adj he with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
  · exact ⟨u, huL, v, hvR, rfl⟩
  · exact ⟨v, hvL, u, huR, Sym2.eq_swap⟩

private lemma eq_of_sym2_eq_bipartite {V : Type*} {L R : Set V} (hdisj : Disjoint L R)
    {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ L) (_hx₂ : x₂ ∈ L) (_hy₁ : y₁ ∈ R) (hy₂ : y₂ ∈ R)
    (heq : s(x₁, y₁) = s(x₂, y₂)) : x₁ = x₂ ∧ y₁ = y₂ := by
  rcases Sym2.eq_iff.mp heq with h | ⟨h₁, _⟩
  · exact h
  · exact absurd (h₁ ▸ hx₁) (Set.disjoint_right.mp hdisj hy₂)

private lemma degree_completeBipartiteGraph (d t : ℕ) (v : Fin d ⊕ Fin t)
    [Fintype ((completeBipartiteGraph (Fin d) (Fin t)).neighborSet v)] :
    (completeBipartiteGraph (Fin d) (Fin t)).degree v =
      match v with | .inl _ => t | .inr _ => d := by
  rw [← ncard_neighborSet]
  rcases v with i | j
  · rw [show (completeBipartiteGraph (Fin d) (Fin t)).neighborSet (.inl i) = Set.range .inr from
      by ext (a | b) <;> simp, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · rw [show (completeBipartiteGraph (Fin d) (Fin t)).neighborSet (.inr j) = Set.range .inl from
      by ext (a | b) <;> simp, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- **Bipartite $B$-coloring theorem** (`thm:bipartite`): for `4 ≤ Δ`, every finite simple
bipartite graph `G` with `G.maxDegree ≤ Δ` and no connected component isomorphic to `K_{Δ,Δ}`
satisfies `bChromaticNumber G ≤ Δ * (Δ - 1)`. -/
theorem thm_bipartite {V : Type*} {Δ : ℕ} (hΔ : 4 ≤ Δ) [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) (hmax : G.maxDegree ≤ Δ)
    (hno : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) :
    bChromaticNumber G ≤ Δ * (Δ - 1) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  obtain ⟨χ⟩ := hG.colorable_lineGraph_maxDegree.mono hmax
  obtain ⟨L, R, hLR⟩ := isBipartite_iff_exists_isBipartiteWith.mp hG
  let leftEnd (e : G.edgeSet) : V := Classical.choose (exists_unique_bipartite_endpoints hLR e)
  let rightEnd (e : G.edgeSet) : V :=
    Classical.choose (Classical.choose_spec (exists_unique_bipartite_endpoints hLR e)).2
  have hleft : ∀ e, leftEnd e ∈ L := fun e ↦
    (Classical.choose_spec (exists_unique_bipartite_endpoints hLR e)).1
  have hright : ∀ e, rightEnd e ∈ R := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (exists_unique_bipartite_endpoints hLR e)).2).1
  have hend_eq : ∀ e : G.edgeSet, (e : Sym2 V) = s(leftEnd e, rightEnd e) := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (exists_unique_bipartite_endpoints hLR e)).2).2
  have hadj_ends : ∀ e : G.edgeSet, G.Adj (leftEnd e) (rightEnd e) := fun e ↦ by
    have hm : (e : Sym2 V) ∈ G.edgeSet := e.2; rwa [hend_eq e] at hm
  let H (i : Fin Δ) : SimpleGraph {e : G.edgeSet // χ e = i} :=
    { Adj := fun e₁ e₂ ↦ AreOppositeInFourCycle G e₁.1 e₂.1
      symm := ⟨fun _ _ h ↦ areOppositeInFourCycle_symm h⟩
      loopless := ⟨fun _ h ↦ areOppositeInFourCycle_ne h rfl⟩ }
  have hmatching : ∀ {i : Fin Δ} {e₁ e₂ : {e : G.edgeSet // χ e = i}} {w : V},
      w ∈ e₁.1.1 → w ∈ e₂.1.1 → e₁ = e₂ := by
    intro i e₁ e₂ w hw₁ hw₂; by_contra hne
    exact χ.valid (lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne (Subtype.ext h), w, hw₁, hw₂⟩)
      (e₁.2.trans e₂.2.symm)
  have hopp_ends : ∀ {e₁ e₂ : G.edgeSet}, AreOppositeInFourCycle G e₁ e₂ →
      G.Adj (leftEnd e₁) (rightEnd e₂) ∧ G.Adj (rightEnd e₁) (leftEnd e₂) := fun {e₁ e₂} ho ↦ by
    obtain ⟨a, b, hua, _, hvb, _, hfeq⟩ :=
      (areOppositeInFourCycle_mk_iff (hadj_ends e₁) e₂).mp
        (by convert ho using 2; exact Subtype.ext (hend_eq e₁).symm)
    obtain ⟨rfl, rfl⟩ := eq_of_sym2_eq_bipartite hLR.disjoint (hleft e₂)
      (hLR.symm.mem_of_mem_adj (hright e₁) hvb) (hright e₂)
      (hLR.mem_of_mem_adj (hleft e₁) hua) ((hend_eq e₂).symm.trans (hfeq.trans Sym2.eq_swap))
    exact ⟨hua, hvb⟩
  have hdegH : ∀ (i : Fin Δ) (e : {e : G.edgeSet // χ e = i}), (H i).degree e ≤ Δ - 1 := by
    intro i e
    have hinj : ∀ f₁ ∈ (H i).neighborFinset e, ∀ f₂ ∈ (H i).neighborFinset e,
        leftEnd f₁.1 = leftEnd f₂.1 → f₁ = f₂ := fun f₁ _ f₂ _ hleq ↦
      hmatching (w := leftEnd f₁.1) (hend_eq f₁.1 ▸ Sym2.mem_mk_left _ _)
        (hleq ▸ hend_eq f₂.1 ▸ Sym2.mem_mk_left _ _)
    have himg_sub : ((H i).neighborFinset e).image (fun f ↦ leftEnd f.1) ⊆
        (G.neighborFinset (rightEnd e.1)).erase (leftEnd e.1) := fun x hx ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      have hadj : AreOppositeInFourCycle G e.1 f.1 := (mem_neighborFinset (H i) e f).mp hf
      have hne_f : f ≠ e := fun h ↦ (H i).ne_of_adj ((mem_neighborFinset (H i) e f).mp hf) h.symm
      exact Finset.mem_erase.mpr ⟨fun h ↦ hne_f (hmatching (w := leftEnd e.1)
        (h ▸ hend_eq f.1 ▸ Sym2.mem_mk_left _ _) (hend_eq e.1 ▸ Sym2.mem_mk_left _ _)),
        (mem_neighborFinset G (rightEnd e.1) (leftEnd f.1)).mpr (hopp_ends hadj).2⟩
    calc (H i).degree e = ((H i).neighborFinset e).card := (card_neighborFinset_eq_degree _ _).symm
      _ = (((H i).neighborFinset e).image (fun f ↦ leftEnd f.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((G.neighborFinset (rightEnd e.1)).erase (leftEnd e.1)).card :=
          Finset.card_le_card himg_sub
      _ = G.degree (rightEnd e.1) - 1 := by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr (hadj_ends e.1).symm),
            card_neighborFinset_eq_degree]
      _ ≤ Δ - 1 := Nat.sub_le_sub_right ((G.degree_le_maxDegree _).trans hmax) 1
  have hfreeH : ∀ i : Fin Δ, (H i).CliqueFree ((Δ - 1) + 1) := by
    intro i S hS; rw [show (Δ - 1) + 1 = Δ by omega] at hS; obtain ⟨hS_cl, hS_card⟩ := hS
    let L₀ : Finset V := S.image (fun f ↦ leftEnd f.1)
    let R₀ : Finset V := S.image (fun f ↦ rightEnd f.1)
    have hL_card : L₀.card = Δ := by
      rw [Finset.card_image_of_injOn fun f₁ _ f₂ _ h ↦ hmatching (w := leftEnd f₁.1)
        (hend_eq f₁.1 ▸ Sym2.mem_mk_left _ _) (by rw [h, hend_eq f₂.1]; exact Sym2.mem_mk_left _ _),
        hS_card]
    have hR_card : R₀.card = Δ := by
      rw [Finset.card_image_of_injOn fun f₁ _ f₂ _ h ↦ hmatching (w := rightEnd f₁.1)
        (hend_eq f₁.1 ▸ Sym2.mem_mk_right _ _)
        (by rw [h, hend_eq f₂.1]; exact Sym2.mem_mk_right _ _), hS_card]
    have hL₀_sub : (L₀ : Set V) ⊆ L := fun x hx ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hleft f.1
    have hR₀_sub : (R₀ : Set V) ⊆ R := fun y hy ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact hright f.1
    have hdisj₀ : Disjoint L₀ R₀ := Finset.disjoint_left.mpr fun x hxL hxR ↦
      Set.disjoint_left.mp hLR.disjoint (hL₀_sub hxL) (hR₀_sub hxR)
    have hcomp_adj : ∀ x ∈ L₀, ∀ y ∈ R₀, G.Adj x y := fun x hx y hy ↦ by
      obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hy
      by_cases h12 : f₁ = f₂
      · subst h12; exact hadj_ends f₁.1
      · exact (hopp_ends (hS_cl hf₁ hf₂ h12)).1
    have hclosed_L : ∀ x ∈ L₀, G.neighborFinset x = R₀ := fun x hx ↦
      (Finset.eq_of_subset_of_card_le
        (fun y hy ↦ (mem_neighborFinset G x y).mpr (hcomp_adj x hx y hy))
        (by rw [card_neighborFinset_eq_degree, hR_card]
            exact (G.degree_le_maxDegree x).trans hmax)).symm
    have hclosed_R : ∀ y ∈ R₀, G.neighborFinset y = L₀ := fun y hy ↦
      (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ (mem_neighborFinset G y x).mpr (hcomp_adj x hx y hy).symm)
        (by rw [card_neighborFinset_eq_degree, hL_card]
            exact (G.degree_le_maxDegree y).trans hmax)).symm
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < L₀.card by omega)
    let C := G.connectedComponentMk u₀
    have hsupp_eq : C.supp = (L₀ : Set V) ∪ (R₀ : Set V) := by
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · obtain ⟨p⟩ := ConnectedComponent.exact ((C.mem_supp_iff w).mp hw)
        have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ L₀ ∪ R₀ → b ∈ L₀ ∪ R₀ := by
          intro a b q ha; induction q with
          | nil => exact ha
          | @cons a c b hac _ ih =>
            refine ih ?_; rcases Finset.mem_union.mp ha with haL | haR
            · exact Finset.mem_union_right _ (hclosed_L a haL ▸ (mem_neighborFinset G a c).mpr hac)
            · exact Finset.mem_union_left _ (hclosed_R a haR ▸ (mem_neighborFinset G a c).mpr hac)
        exact (by simpa using hwalk p.reverse (Finset.mem_union_left R₀ hu₀) :
          w ∈ (L₀ : Set V) ∪ R₀)
      · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < R₀.card by omega)
        have hu₀y₀ : G.Adj u₀ y₀ := hcomp_adj u₀ hu₀ y₀ hy₀
        rcases hw with hwL | hwR
        · exact (C.mem_supp_iff w).mpr (ConnectedComponent.sound
            ((hcomp_adj w hwL y₀ hy₀).reachable.trans hu₀y₀.symm.reachable))
        · exact (C.mem_supp_iff w).mpr (ConnectedComponent.sound
            (hcomp_adj u₀ hu₀ w hwR).symm.reachable)
    let eL : Fin Δ ≃ L₀ := (L₀.equivFinOfCardEq hL_card).symm
    let eR : Fin Δ ≃ R₀ := (R₀.equivFinOfCardEq hR_card).symm
    let toF : Fin Δ ⊕ Fin Δ → C.supp := fun
      | .inl i => ⟨(eL i).1, hsupp_eq.symm ▸ Or.inl (eL i).2⟩
      | .inr j => ⟨(eR j).1, hsupp_eq.symm ▸ Or.inr (eR j).2⟩
    let invF : C.supp → Fin Δ ⊕ Fin Δ := fun ⟨v, hv⟩ ↦
      if hvL : v ∈ L₀ then .inl (eL.symm ⟨v, hvL⟩)
      else .inr (eR.symm ⟨v, (hsupp_eq ▸ hv).resolve_left hvL⟩)
    have hiso : completeBipartiteGraph (Fin Δ) (Fin Δ) ≃g G.induce C.supp :=
      { toFun := toF, invFun := invF
        left_inv := fun
          | .inl i => by simp [toF, invF]
          | .inr j => by
            have hnotL : (eR j).1 ∉ L₀ := fun h ↦ Finset.disjoint_left.mp hdisj₀ h (eR j).2
            simp [toF, invF, hnotL]
        right_inv := fun ⟨v, hv⟩ ↦ by by_cases hvL : v ∈ L₀ <;> simp [toF, invF, hvL]
        map_rel_iff' := fun {a b} ↦ by
          rcases a with i | i <;> rcases b with j | j
          · simp only [toF, Equiv.coe_fn_mk, comap_adj, Function.Embedding.subtype_apply,
              completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
              and_false, and_true, or_self, iff_false]
            intro hadj
            exact Set.disjoint_left.mp hLR.disjoint (hL₀_sub (eL j).2)
              (hLR.mem_of_mem_adj (hL₀_sub (eL i).2) hadj)
          · simp only [toF, Equiv.coe_fn_mk, comap_adj, Function.Embedding.subtype_apply,
              completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self,
              Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false, iff_true]
            exact hcomp_adj (eL i).1 (eL i).2 (eR j).1 (eR j).2
          · simp only [toF, Equiv.coe_fn_mk, comap_adj, Function.Embedding.subtype_apply,
              completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true, Sum.isRight_inl,
              and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true, iff_true]
            exact (hcomp_adj (eL j).1 (eL j).2 (eR i).1 (eR i).2).symm
          · simp only [toF, Equiv.coe_fn_mk, comap_adj, Function.Embedding.subtype_apply,
              completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true, Sum.isRight_inr,
              and_true, and_false, or_self, iff_false]
            intro hadj
            exact Set.disjoint_right.mp hLR.disjoint (hR₀_sub (eR j).2)
              (hLR.symm.mem_of_mem_adj (hR₀_sub (eR i).2) hadj) }
    exact (hno C).elim hiso.symm
  let ψ : ∀ i : Fin Δ, (H i).Coloring (Fin (Δ - 1)) := fun i ↦ Classical.choice
    (colorable_of_forall_degree_le_of_cliqueFree (by omega) (hdegH i) (hfreeH i))
  let ψ' (e : G.edgeSet) : Fin (Δ - 1) := ψ (χ e) ⟨e, rfl⟩
  have hψ'_eq : ∀ {i} (e : G.edgeSet) (he : χ e = i), ψ' e = ψ i ⟨e, he⟩ := fun e he ↦ by
    subst he; rfl
  let Φ : G.edgeSet → Fin Δ × Fin (Δ - 1) := fun e ↦ (χ e, ψ' e)
  have hΦ : IsBColoring G Φ := isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj heq ↦ by
    have hfst : χ e₁ = χ e₂ := congrArg Prod.fst heq
    have hsnd : ψ' e₁ = ψ' e₂ := congrArg Prod.snd heq
    rcases bConflictGraph_adj.mp hadj with hl | ho
    · exact χ.valid hl hfst
    · rw [hψ'_eq e₁ rfl, hψ'_eq e₂ hfst.symm] at hsnd
      exact (ψ (χ e₁)).valid (show (H (χ e₁)).Adj ⟨e₁, rfl⟩ ⟨e₂, hfst.symm⟩ from ho) hsnd
  exact (hΦ.isBColorable_of_card_le (by simp)).bChromaticNumber_le

/-- **Sharpness of `thm_bipartite` at `K_{Δ, Δ - 1}`** (`rem:bipartite-sharp`): for `2 ≤ Δ`,
`K_{Δ, Δ - 1}` is bipartite, has `maxDegree ≤ Δ`, has no `K_{Δ,Δ}` component, and satisfies
`bChromaticNumber = Δ * (Δ - 1)`. -/
theorem rem_bipartite_sharp_completeBipartite {Δ : ℕ} (hΔ : 2 ≤ Δ)
    [DecidableRel (completeBipartiteGraph (Fin Δ) (Fin (Δ - 1))).Adj] :
    (completeBipartiteGraph (Fin Δ) (Fin (Δ - 1))).IsBipartite ∧
      (completeBipartiteGraph (Fin Δ) (Fin (Δ - 1))).maxDegree ≤ Δ ∧
      (∀ C : (completeBipartiteGraph (Fin Δ) (Fin (Δ - 1))).ConnectedComponent,
        IsEmpty ((completeBipartiteGraph (Fin Δ) (Fin (Δ - 1))).induce C.supp ≃g
          completeBipartiteGraph (Fin Δ) (Fin Δ))) ∧
      bChromaticNumber (completeBipartiteGraph (Fin Δ) (Fin (Δ - 1))) = Δ * (Δ - 1) := by
  classical
  refine ⟨IsBipartite.completeBipartiteGraph _ _, ?_, fun C ↦ ⟨fun Φ ↦ ?_⟩,
    bChromaticNumber_completeBipartiteGraph Δ (Δ - 1)⟩
  · refine (completeBipartiteGraph (Fin Δ) (Fin (Δ - 1))).maxDegree_le_of_forall_degree_le Δ ?_
    rintro (i | j)
    · simp [degree_completeBipartiteGraph]
    · simp [degree_completeBipartiteGraph]
  · have hle : Fintype.card C.supp ≤ Fintype.card (Fin Δ ⊕ Fin (Δ - 1)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have heq := Fintype.card_congr Φ.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hle heq; omega

/-- The complete bipartite graph $K_{\Delta,\Delta} - e$ obtained by removing edge `a_0 b_0`. -/
abbrev completeBipartiteMinusEdge (Δ : ℕ) : SimpleGraph (Fin Δ ⊕ Fin Δ) :=
  (completeBipartiteGraph (Fin Δ) (Fin Δ)).deleteEdges
    {e | ∃ h : 0 < Δ, e = s(Sum.inl ⟨0, h⟩, Sum.inr ⟨0, h⟩)}

/-- **Sharpness of `thm_bipartite` at `K_{Δ, Δ} - e`** (`rem:bipartite-sharp`): for `2 ≤ Δ`,
`K_{Δ, Δ} - e` is connected, bipartite, has maximum degree `Δ`, has no `K_{Δ,Δ}` component,
and satisfies `bChromaticNumber = Δ * (Δ - 1)`. -/
theorem rem_bipartite_sharp_deleteEdge {Δ : ℕ} (hΔ : 2 ≤ Δ)
    [DecidableRel (completeBipartiteMinusEdge Δ).Adj] :
    (completeBipartiteMinusEdge Δ).Connected ∧
      (completeBipartiteMinusEdge Δ).IsBipartite ∧
      (completeBipartiteMinusEdge Δ).maxDegree = Δ ∧
      (∀ C : (completeBipartiteMinusEdge Δ).ConnectedComponent,
        IsEmpty ((completeBipartiteMinusEdge Δ).induce C.supp ≃g
          completeBipartiteGraph (Fin Δ) (Fin Δ))) ∧
      bChromaticNumber (completeBipartiteMinusEdge Δ) = Δ * (Δ - 1) := by
  classical
  have hz0 : 0 < Δ := by omega
  let z : Fin Δ := ⟨0, hz0⟩; let o : Fin Δ := ⟨1, hΔ⟩
  let G := completeBipartiteMinusEdge Δ
  have hoz : o ≠ z := fun h ↦ by have := congrArg Fin.val h; simp [o, z] at this
  have hG_adj : ∀ i j : Fin Δ, G.Adj (.inl i) (.inr j) ↔ i ≠ z ∨ j ≠ z := fun i j ↦ by
    simp only [G, completeBipartiteMinusEdge, deleteEdges_adj, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isRight_inr, and_self, Set.mem_ofPred_eq, Sym2.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, or_false]
    exact ⟨fun ⟨_, h⟩ ↦ not_and_or.mp fun ⟨hi, hj⟩ ↦ h ⟨hz0, hi, hj⟩,
      fun h ↦ ⟨Or.inl trivial, fun ⟨_, hi, hj⟩ ↦ h.elim (· hi) (· hj)⟩⟩
  have hconn : G.Connected := by
    have : Nonempty (Fin Δ ⊕ Fin Δ) := ⟨.inl z⟩
    refine Connected.mk fun u v ↦ ?_
    have hreach : ∀ w : Fin Δ ⊕ Fin Δ, G.Reachable (.inr o) w := by
      rintro (i | j)
      · exact ((hG_adj i o).mpr (Or.inr hoz)).symm.reachable
      · exact (((hG_adj o o).mpr (Or.inr hoz)).symm.reachable).trans
          ((hG_adj o j).mpr (Or.inl hoz)).reachable
    exact (hreach u).symm.trans (hreach v)
  have hbip : G.IsBipartite :=
    (IsBipartite.completeBipartiteGraph (Fin Δ) (Fin Δ)).of_hom (Hom.ofLE (deleteEdges_le _))
  have hdeg_le : ∀ w : Fin Δ ⊕ Fin Δ, G.degree w ≤ Δ := fun w ↦ by
    have hle : G.degree w ≤ (completeBipartiteGraph (Fin Δ) (Fin Δ)).degree w :=
      degree_le_of_le (deleteEdges_le _)
    rw [degree_completeBipartiteGraph] at hle; rcases w with i | j <;> exact hle
  have hdeg_o : G.degree (.inl o) = Δ := by
    rw [← ncard_neighborSet, show G.neighborSet (.inl o) = Set.range .inr from by
      ext (i | j) <;> [simp [G]; simp [mem_neighborSet, (hG_adj o j).mpr (Or.inl hoz)]],
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  have hdeg_z : G.degree (.inl z) = Δ - 1 := by
    rw [← ncard_neighborSet, show G.neighborSet (.inl z) = Sum.inr '' ({z}ᶜ : Set (Fin Δ)) from by
      ext (i | j) <;> [simp [G]; simp [mem_neighborSet, hG_adj z j]],
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_fin]
  have hmax : G.maxDegree = Δ := le_antisymm (G.maxDegree_le_of_forall_degree_le Δ hdeg_le)
    (hdeg_o.symm.le.trans (G.degree_le_maxDegree (.inl o)))
  have hnoK : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) := fun C ↦ ⟨fun Φ ↦ by
    have huniv : C.supp = Set.univ := by
      ext w; simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      obtain ⟨r, hr⟩ := C.nonempty_supp
      exact (ConnectedComponent.eq.mpr (hconn r w)).symm.trans hr
    let zC : C.supp := ⟨.inl z, huniv.symm ▸ trivial⟩
    have : Fintype C.supp := Fintype.ofFinite _
    have : Fintype ((G.induce C.supp).neighborSet zC) := Fintype.ofFinite _
    have hdeg_zC : (G.induce C.supp).degree zC = Δ - 1 := by
      rw [← ncard_neighborSet, show (G.induce C.supp).neighborSet zC =
        (fun w : Fin Δ ⊕ Fin Δ ↦ ⟨w, huniv.symm ▸ trivial⟩) '' G.neighborSet (.inl z) from by
        ext ⟨w, hw⟩; simp [mem_neighborSet, zC],
        Set.ncard_image_of_injective _ (fun a b h ↦ by simpa using h), ncard_neighborSet, hdeg_z]
    have hdeg_K : (completeBipartiteGraph (Fin Δ) (Fin Δ)).degree (Φ zC) = Δ := by
      rw [degree_completeBipartiteGraph]; rcases Φ zC with _ | _ <;> rfl
    have heq := Φ.degree_eq zC; rw [hdeg_zC, hdeg_K] at heq; omega⟩
  have hlb : Δ * (Δ - 1) ≤ bChromaticNumber G := by
    let mkE (p : Fin Δ × {j : Fin Δ // j ≠ z}) : G.edgeSet :=
      ⟨s(.inl p.1, .inr p.2.1), (hG_adj p.1 p.2.1).mpr (Or.inr p.2.2)⟩
    have hmkE_inj : Function.Injective mkE := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Prod.ext (Sum.inl.inj h₁) (Subtype.ext (Sum.inr.inj h₂))
      · exact absurd h₁ Sum.inl_ne_inr
    let S : Finset G.edgeSet := Finset.univ.image mkE
    have hS_cl : (bConflictGraph G).IsClique S := fun e₁ he₁ e₂ he₂ hne ↦ by
      obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂
      rw [bConflictGraph_adj]
      by_cases hi : i₁ = i₂
      · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨hne, .inl i₁,
          Sym2.mem_mk_left _ _, hi ▸ Sym2.mem_mk_left _ _⟩)
      · by_cases hj : j₁.1 = j₂.1
        · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨hne, .inr j₁.1,
            Sym2.mem_mk_right _ _, hj ▸ Sym2.mem_mk_right _ _⟩)
        · exact Or.inr (areOppositeInFourCycle_iff.mpr ⟨.inl i₁, .inr j₁.1, .inl i₂, .inr j₂.1,
            Sum.inl_ne_inr, fun h ↦ hi (Sum.inl.inj h), Sum.inl_ne_inr, Sum.inr_ne_inl,
            fun h ↦ hj (Sum.inr.inj h), Sum.inl_ne_inr, rfl, rfl,
            (hG_adj i₁ j₁.1).mpr (Or.inr j₁.2), ((hG_adj i₂ j₁.1).mpr (Or.inr j₁.2)).symm,
            (hG_adj i₂ j₂.1).mpr (Or.inr j₂.2), ((hG_adj i₁ j₂.1).mpr (Or.inr j₂.2)).symm⟩)
    have hS_card : S.card = Δ * (Δ - 1) := by
      have hc : Fintype.card {j : Fin Δ // j ≠ z} = Δ - 1 := by
        rw [Fintype.card_subtype, show (Finset.univ.filter fun j : Fin Δ ↦ j ≠ z) =
          Finset.univ.erase z from by ext; simp, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_image_of_injective _ hmkE_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, hc]
    refine le_bChromaticNumber_iff_of_finite.mpr fun m hm ↦ ?_
    rw [isBColorable_def] at hm; obtain ⟨c, hc⟩ := hm
    have hinj : Set.InjOn c S := fun e₁ he₁ e₂ he₂ heq ↦ by
      by_contra hne
      exact isBColoring_iff_forall_bConflictGraph.mp hc e₁ e₂ (hS_cl he₁ he₂ hne) heq
    calc Δ * (Δ - 1) = S.card := hS_card.symm
      _ = (S.image c).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Finset.card_fin m
  have hub : bChromaticNumber G ≤ Δ * (Δ - 1) := by
    let Pal := (Fin (Δ - 1) × Fin (Δ - 1)) ⊕ Fin (Δ - 1)
    have hPal : Fintype.card Pal = Δ * (Δ - 1) := by
      simp only [Pal, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have he_ends : ∀ e : G.edgeSet, ∃ i j : Fin Δ, (i ≠ z ∨ j ≠ z) ∧
        e.1 = s(Sum.inl i, Sum.inr j) := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := (G.mem_edgeSet).mp he
      rcases a with i | j <;> rcases b with i' | j'
      · simp [G] at hadj
      · exact ⟨i, j', (hG_adj i j').mp hadj, rfl⟩
      · exact ⟨i', j, (hG_adj i' j).mp hadj.symm, Sym2.eq_swap⟩
      · simp [G] at hadj
    let colIJ (i j : Fin Δ) : (Fin (Δ - 1) × Fin (Δ - 1)) ⊕ Fin (Δ - 1) :=
      if i.1 = 0 then .inr ⟨j.1 - 1, by omega⟩
      else if j.1 = 0 then .inr ⟨i.1 - 1, by omega⟩
      else .inl (⟨i.1 - 1, by omega⟩, ⟨j.1 - 1, by omega⟩)
    let c : G.edgeSet → Pal := fun e ↦
      colIJ (Classical.choose (he_ends e)) (Classical.choose (Classical.choose_spec (he_ends e)))
    have hc_eq : ∀ {e : G.edgeSet} {i j : Fin Δ}, e.1 = s(Sum.inl i, Sum.inr j) →
        c e = colIJ i j := fun {e i j} heq ↦ by
      have heq' : s(Sum.inl (Classical.choose (he_ends e)),
          Sum.inr (Classical.choose (Classical.choose_spec (he_ends e)))) =
          s(Sum.inl i, Sum.inr j) :=
        (Classical.choose_spec (Classical.choose_spec (he_ends e))).2.symm.trans heq
      rcases Sym2.eq_iff.mp heq' with ⟨hi, hj⟩ | ⟨h1, _⟩
      · obtain rfl := Sum.inl.inj hi; obtain rfl := Sum.inr.inj hj; rfl
      · exact absurd h1 Sum.inl_ne_inr
    have hcol_ne : ∀ {i₁ j₁ i₂ j₂ : Fin Δ}, (i₁ ≠ z ∨ j₁ ≠ z) → (i₂ ≠ z ∨ j₂ ≠ z) →
        ((i₁ = i₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ i₁ ≠ i₂) ∨
          (i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ (i₁ ≠ z ∨ j₂ ≠ z) ∧ (i₂ ≠ z ∨ j₁ ≠ z))) →
        colIJ i₁ j₁ ≠ colIJ i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ hij₁ hij₂ hcond heq
      have h0 : ∀ x : Fin Δ, x = z ↔ x.1 = 0 := fun x ↦ by simp [Fin.ext_iff, z]
      simp only [ne_eq, h0, Fin.ext_iff] at hij₁ hij₂ hcond
      dsimp only [colIJ] at heq
      split_ifs at heq <;> simp at heq <;>
        rcases hcond with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega
    have hc_B : IsBColoring G c := isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj heq ↦ by
      obtain ⟨i₁, j₁, hij₁, he₁⟩ := he_ends e₁; obtain ⟨i₂, j₂, hij₂, he₂⟩ := he_ends e₂
      rw [hc_eq he₁, hc_eq he₂] at heq; refine hcol_ne hij₁ hij₂ ?_ heq
      rcases bConflictGraph_adj.mp hadj with hl | ho
      · obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hl
        rw [he₁, Sym2.mem_iff] at hw₁; rw [he₂, Sym2.mem_iff] at hw₂
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with hw | hw
        · exact Or.inl ⟨Sum.inl.inj hw, fun hj ↦
            hne (Subtype.ext (by rw [he₁, he₂, Sum.inl.inj hw, hj]))⟩
        · exact absurd hw Sum.inl_ne_inr
        · exact absurd hw Sum.inr_ne_inl
        · exact Or.inr (Or.inl ⟨Sum.inr.inj hw, fun hi ↦
            hne (Subtype.ext (by rw [he₁, he₂, Sum.inr.inj hw, hi]))⟩)
      · obtain ⟨a, b, hua, hav, hvb, hbu, hfeq⟩ :=
          (areOppositeInFourCycle_mk_iff ((G.mem_edgeSet).mp (he₁ ▸ e₁.2)) e₂).mp
            (by convert ho using 2; exact Subtype.ext he₁.symm)
        have haR : ∃ j : Fin Δ, a = .inr j := by
          rcases a with i' | j'
          · exact absurd hua (by simp [G])
          · exact ⟨j', rfl⟩
        have hbL : ∃ i : Fin Δ, b = .inl i := by
          rcases b with i' | j'
          · exact ⟨i', rfl⟩
          · exact absurd hvb (by simp [G])
        obtain ⟨j', rfl⟩ := haR; obtain ⟨i', rfl⟩ := hbL
        rcases Sym2.eq_iff.mp (Sym2.eq_swap.trans (hfeq.symm.trans he₂)) with ⟨hi', hj'⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inl.inj hi'; obtain rfl := Sum.inr.inj hj'
          exact Or.inr (Or.inr ⟨fun h ↦ hbu (by rw [h]), fun h ↦ hav (by rw [h]),
            (hG_adj i₁ j').mp hua, (hG_adj i' j₁).mp hvb.symm⟩)
        · exact absurd h1 Sum.inl_ne_inr
    exact (hc_B.isBColorable_of_card_le hPal.le).bChromaticNumber_le
  exact ⟨hconn, hbip, hmax, hnoK, le_antisymm hub hlb⟩

end BipartiteCase

end Papers.arxiv_2609_02845
