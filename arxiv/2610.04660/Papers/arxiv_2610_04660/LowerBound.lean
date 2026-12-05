module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.CactusRoot
public import Papers.arxiv_2610_04660.CoreAndMain

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sharpness Lower-Bound Constructions (`prop:lower`) and Asymptotic Corollary (`cor:asymptotic`)

Formalizes the even-diameter and odd-diameter bridgeless cactus constructions `evenCactus r`
(`d = 2 * r`, `r ≥ 1`) and `oddCactus r` (`d = 2 * r + 1`, `r ≥ 0`), proves Proposition
`prop:lower`, and derives Corollary `cor:asymptotic` of Ai, Feng, Lei, and Ren, *The asymptotic
maximum oriented diameter of graphs* (`arXiv:2610.04660`).

## Main declarations

- `Papers.arxiv_2610_04660.blockNbr`, `Papers.arxiv_2610_04660.blockBody`: non-root
  attachment neighborhood and subgraph of `cactusBlock r`.
- `Papers.arxiv_2610_04660.evenCactus`, `Papers.arxiv_2610_04660.evenCactus_isCactus`,
  `Papers.arxiv_2610_04660.evenCactus_isEdgeConnected_two`,
  `Papers.arxiv_2610_04660.evenCactus_diam`, `Papers.arxiv_2610_04660.evenCactus_orientedDiam`:
  even-diameter lower-bound cactus (`d = 2 * r`, `r ≥ 1`).
- `Papers.arxiv_2610_04660.oddCactusHalf`, `Papers.arxiv_2610_04660.oddCactus`,
  `Papers.arxiv_2610_04660.oddCycEmb`, `Papers.arxiv_2610_04660.oddLeftEmb`,
  `Papers.arxiv_2610_04660.oddRightEmb`, `Papers.arxiv_2610_04660.oddNonLeftSet`,
  `Papers.arxiv_2610_04660.oddNonRightSet`, `Papers.arxiv_2610_04660.oddCactus_isCactus`,
  `Papers.arxiv_2610_04660.oddCactus_isEdgeConnected_two`,
  `Papers.arxiv_2610_04660.oddCactus_diam`, `Papers.arxiv_2610_04660.oddCactus_orientedDiam`:
  odd-diameter lower-bound cactus (`d = 2 * r + 1`, `r ≥ 0`).
- `Papers.arxiv_2610_04660.cactus_lower_bound`: Proposition `prop:lower`.
- `Papers.arxiv_2610_04660.asymptotic_maxOrientedDiam_bounds`,
  `Papers.arxiv_2610_04660.asymptotic_maxOrientedDiam_isBigO`,
  `Papers.arxiv_2610_04660.tendsto_maxOrientedDiam_div_sq`: Corollary `cor:asymptotic`.

## Source correspondence

- `prop:lower` (`new4__2_.tex:569-615`).
- `cor:asymptotic` (`new4__2_.tex:617-632`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Relation

section BlockAttachmentHelpers

/-- Non-root neighbors of the root `none` in `cactusBlock r`. -/
def blockNbr (r : ℕ) : Set (BVertOther r) := {x | (cactusBlock r).Adj none (some x)}

/-- Definitional unfolding of `blockNbr`. -/
theorem blockNbr_def (r : ℕ) : blockNbr r = {x | (cactusBlock r).Adj none (some x)} := by
  rw [blockNbr]

/-- Membership characterization for `blockNbr`. -/
@[simp, grind =]
theorem mem_blockNbr_iff {r : ℕ} {x : BVertOther r} :
    x ∈ blockNbr r ↔ (cactusBlock r).Adj none (some x) := by rw [blockNbr_def]; rfl

/-- Induced subgraph of `cactusBlock r` on its non-root vertices `BVertOther r`. -/
def blockBody (r : ℕ) : SimpleGraph (BVertOther r) := (cactusBlock r).comap some

/-- Definitional unfolding of `blockBody`. -/
theorem blockBody_def (r : ℕ) : blockBody r = (cactusBlock r).comap some := by rw [blockBody]

/-- Adjacency characterization for `blockBody`. -/
@[simp, grind =]
theorem blockBody_adj {r : ℕ} {x y : BVertOther r} :
    (blockBody r).Adj x y ↔ (cactusBlock r).Adj (some x) (some y) := by rw [blockBody_def]; rfl

private def attachBlockIso (r : ℕ) :
    attachGraph (⊥ : SimpleGraph Unit) () (blockNbr r) (blockBody r) ≃g cactusBlock r where
  toFun := Sum.elim (fun _ ↦ none) some
  invFun | none => Sum.inl () | some x => Sum.inr x
  left_inv x := by rcases x with ⟨⟩ | x <;> rfl
  right_inv x := by rcases x with _ | x <;> rfl
  map_rel_iff' {a b} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases a with ⟨⟩ | x <;> rcases b with ⟨⟩ | y
    · simp only [Sum.elim_inl, attachGraph_adj_inl_inl, SimpleGraph.bot_adj]
      exact iff_false_intro ((cactusBlock r).loopless.irrefl none)
    · simp only [Sum.elim_inl, Sum.elim_inr, attachGraph_adj_inl_inr, true_and, mem_blockNbr_iff]
    · simp only [Sum.elim_inr, Sum.elim_inl, attachGraph_adj_inr_inl, true_and, mem_blockNbr_iff]
      exact @SimpleGraph.adj_comm _ (cactusBlock r) (some x) none
    · simp only [Sum.elim_inr, attachGraph_adj_inr_inr, blockBody_adj]

private def attachRightBlockIso {V : Type*} (G : SimpleGraph V) (v₀ : V) (r : ℕ) :
    (attachGraph G v₀ (blockNbr r) (blockBody r)).induce (attachRightSet v₀ (BVertOther r)) ≃g
      cactusBlock r :=
  (attachRightIso G v₀ (blockNbr r) (blockBody r)).symm.trans (attachBlockIso r)

private def attachBlockEmb {V : Type*} (G : SimpleGraph V) (v₀ : V) (r : ℕ) :
    cactusBlock r ↪g attachGraph G v₀ (blockNbr r) (blockBody r) where
  toFun u := Option.casesOn u (.inl v₀) .inr
  inj' := by rintro (_ | x) (_ | y) h <;> cases h <;> rfl
  map_rel_iff' {u v} := by
    rcases u with _ | x <;> rcases v with _ | y
    · change (attachGraph G v₀ _ _).Adj (.inl v₀) (.inl v₀) ↔ (cactusBlock r).Adj none none
      rw [attachGraph_adj_inl_inl]
      exact ⟨fun h ↦ absurd h (G.loopless.irrefl v₀),
        fun h ↦ absurd h ((cactusBlock r).loopless.irrefl none)⟩
    · change (attachGraph G v₀ _ _).Adj (.inl v₀) (.inr y) ↔ (cactusBlock r).Adj none (some y)
      rw [attachGraph_adj_inl_inr, mem_blockNbr_iff]; exact and_iff_right rfl
    · change (attachGraph G v₀ _ _).Adj (.inr x) (.inl v₀) ↔ (cactusBlock r).Adj (some x) none
      rw [attachGraph_adj_inr_inl, mem_blockNbr_iff]
      exact (and_iff_right rfl).trans (@SimpleGraph.adj_comm _ (cactusBlock r) none (some x))
    · change (attachGraph G v₀ _ _).Adj (.inr x) (.inr y) ↔ (cactusBlock r).Adj (some x) (some y)
      rw [attachGraph_adj_inr_inr, blockBody_adj]

private lemma attachBlockEmb_apply_some {V : Type*} (G : SimpleGraph V) (v₀ : V) (r : ℕ)
    (x : BVertOther r) : attachBlockEmb G v₀ r (some x) = Sum.inr x := rfl

private lemma attachBlockEmb_range_boundary {V : Type*} (G : SimpleGraph V) (v₀ : V) (r : ℕ) :
    ∀ u ∈ Set.range (attachBlockEmb G v₀ r), ∀ w ∉ Set.range (attachBlockEmb G v₀ r),
      (attachGraph G v₀ (blockNbr r) (blockBody r)).Adj u w →
        u = attachBlockEmb G v₀ r none := by
  rintro u ⟨_ | x, rfl⟩ w hw hadj
  · rfl
  · rcases w with v | y
    · rw [attachBlockEmb_apply_some, attachGraph_adj_inr_inl] at hadj
      exact absurd (hadj.1 ▸ ⟨none, rfl⟩) hw
    · exact absurd ⟨some y, rfl⟩ hw

private lemma isOrientationOf_mk {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hanti : ∀ u v, D.Adj u v → ¬ D.Adj v u)
    (hsym : ∀ u v, G.Adj u v ↔ D.Adj u v ∨ D.Adj v u) : D.IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨hanti, ?_⟩
  ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ (hsym u v).mpr h, fun h ↦ ⟨G.ne_of_adj h, (hsym u v).mp h⟩⟩

private lemma digraph_dist_le_of_adj_map {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (f : V → W) (hf : ∀ {a b}, D₁.Adj a b → D₂.Adj (f a) (f b))
    (hsc₁ : D₁.IsStronglyConnected) (hsc₂ : D₂.IsStronglyConnected) (u v : V) :
    D₂.dist (f u) (f v) ≤ D₁.dist u v := by
  rw [← Nat.cast_le (α := ℕ∞), hsc₂.natCast_dist_eq_edist, hsc₁.natCast_dist_eq_edist]
  exact Digraph.Hom.edist_le ⟨f, @hf⟩ u v

private lemma orientation_symm_of_adj_iff {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) (u v : V) : G.Adj u v ↔ D.Adj u v ∨ D.Adj v u :=
  ⟨hor.adj_or_adj_of_adj, fun h ↦ h.elim hor.adj_of_adj (fun h' ↦ (hor.adj_of_adj h').symm)⟩

private def attachBlockDigraph {V : Type*} (D : Digraph V) (v₀ : V) (r : ℕ)
    (D_B : Digraph (BVert r)) : Digraph (V ⊕ BVertOther r) where
  Adj
    | .inl u, .inl v => D.Adj u v
    | .inr x, .inr y => D_B.Adj (some x) (some y)
    | .inl u, .inr y => u = v₀ ∧ D_B.Adj none (some y)
    | .inr x, .inl v => v = v₀ ∧ D_B.Adj (some x) none

private lemma attachBlockDigraph_right_adj {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    {v₀ : V} {r : ℕ} {D_B : Digraph (BVert r)} (hor_B : D_B.IsOrientationOf (cactusBlock r))
    {a b : BVert r} (hab : D_B.Adj a b) :
    (attachBlockDigraph D v₀ r D_B).Adj (attachBlockEmb G v₀ r a) (attachBlockEmb G v₀ r b) := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact absurd hab (hor_B.isOriented.not_adj_symm hab)
  · exact ⟨rfl, hab⟩
  · exact ⟨rfl, hab⟩
  · exact hab

private lemma isOrientationOf_attachBlockDigraph {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    {v₀ : V} {r : ℕ} {D_B : Digraph (BVert r)}
    (hor : D.IsOrientationOf G) (hor_B : D_B.IsOrientationOf (cactusBlock r)) :
    (attachBlockDigraph D v₀ r D_B).IsOrientationOf
      (attachGraph G v₀ (blockNbr r) (blockBody r)) := by
  refine isOrientationOf_mk ?_ ?_
  · rintro (u | x) (v | y) h1 h2
    · exact hor.isOriented.not_adj_symm h1 h2
    · exact hor_B.isOriented.not_adj_symm h1.2 h2.2
    · exact hor_B.isOriented.not_adj_symm h1.2 h2.2
    · exact hor_B.isOriented.not_adj_symm h1 h2
  · rintro (u | x) (v | y)
    · rw [attachGraph_adj_inl_inl]; exact orientation_symm_of_adj_iff hor u v
    · rw [attachGraph_adj_inl_inr, mem_blockNbr_iff, orientation_symm_of_adj_iff hor_B]
      exact and_or_left
    · rw [attachGraph_adj_inr_inl, mem_blockNbr_iff, orientation_symm_of_adj_iff hor_B]
      exact and_or_left.trans or_comm
    · rw [attachGraph_adj_inr_inr, blockBody_adj]; exact orientation_symm_of_adj_iff hor_B _ _

private lemma isStronglyConnected_attachBlockDigraph {V : Type*} {G : SimpleGraph V}
    {D : Digraph V} {v₀ : V} {r : ℕ} {D_B : Digraph (BVert r)}
    (hor_B : D_B.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected)
    (hsc_B : D_B.IsStronglyConnected) :
    (attachBlockDigraph D v₀ r D_B).IsStronglyConnected := by
  let D' := attachBlockDigraph D v₀ r D_B
  have hL : ∀ u v : V, ReflTransGen D'.Adj (.inl u) (.inl v) :=
    fun u v ↦ ReflTransGen.lift Sum.inl (fun _ _ h ↦ h) u v (hsc u v)
  have hR : ∀ a b : BVert r,
      ReflTransGen D'.Adj (attachBlockEmb G v₀ r a) (attachBlockEmb G v₀ r b) :=
    fun a b ↦ ReflTransGen.lift (attachBlockEmb G v₀ r)
      (fun _ _ h ↦ attachBlockDigraph_right_adj hor_B h) a b (hsc_B a b)
  have hroot : ∀ p : V ⊕ BVertOther r,
      ReflTransGen D'.Adj p (.inl v₀) ∧ ReflTransGen D'.Adj (.inl v₀) p := by
    rintro (u | x)
    · exact ⟨hL u v₀, hL v₀ u⟩
    · exact ⟨hR (some x) none, hR none (some x)⟩
  exact fun a b ↦ (hroot a).1.trans (hroot b).2

end BlockAttachmentHelpers

section EvenCactus

/-! ### Even-Diameter Cactus (`d = 2 * r`, `r ≥ 1`) -/

/-- Even-diameter cactus `G_{2r}` obtained by identifying two copies of `B_r` at their roots. -/
def evenCactus (r : ℕ) : SimpleGraph (BVert r ⊕ BVertOther r) :=
  attachGraph (cactusBlock r) none (blockNbr r) (blockBody r)

/-- Definitional unfolding of `evenCactus`. -/
theorem evenCactus_def (r : ℕ) :
    evenCactus r = attachGraph (cactusBlock r) none (blockNbr r) (blockBody r) := by
  rw [evenCactus]

private def evenLeftEmb (r : ℕ) : cactusBlock r ↪g evenCactus r :=
  attachGraphInlEmb (cactusBlock r) none (blockNbr r) (blockBody r)

private def evenRightEmb (r : ℕ) : cactusBlock r ↪g evenCactus r :=
  attachBlockEmb (cactusBlock r) none r

private lemma evenLeftEmb_none (r : ℕ) : evenLeftEmb r none = evenRightEmb r none := rfl

private lemma evenLeftEmb_range_boundary (r : ℕ) :
    ∀ u ∈ Set.range (evenLeftEmb r), ∀ w ∉ Set.range (evenLeftEmb r),
      (evenCactus r).Adj u w → u = evenLeftEmb r none := by
  rintro u ⟨x, rfl⟩ w hw hadj
  rcases w with y | y
  · exact absurd ⟨y, rfl⟩ hw
  · change (evenCactus r).Adj (.inl x) (.inr y) at hadj
    rw [evenCactus_def, attachGraph_adj_inl_inr] at hadj
    exact congrArg (evenLeftEmb r) hadj.1

private lemma evenRightEmb_range_boundary (r : ℕ) :
    ∀ u ∈ Set.range (evenRightEmb r), ∀ w ∉ Set.range (evenRightEmb r),
      (evenCactus r).Adj u w → u = evenRightEmb r none :=
  attachBlockEmb_range_boundary (cactusBlock r) none r

private lemma evenRightEmb_some_notMem_range_evenLeftEmb (r : ℕ) (y : BVertOther r) :
    evenRightEmb r (some y) ∉ Set.range (evenLeftEmb r) := by rintro ⟨x, h⟩; cases h

/-- `evenCactus r` is a cactus graph for every `r : ℕ`. -/
theorem evenCactus_isCactus (r : ℕ) : (evenCactus r).IsCactus := by
  rw [evenCactus_def]
  exact (cactusBlock_isCactus r).attachGraph
    ((attachRightBlockIso (cactusBlock r) none r).isCactus_iff.mp (cactusBlock_isCactus r))

/-- `evenCactus r` is `2`-edge-connected (bridgeless) for every `r : ℕ`. -/
theorem evenCactus_isEdgeConnected_two (r : ℕ) : (evenCactus r).IsEdgeConnected 2 := by
  obtain ⟨D₀, hor₀, hsc₀⟩ := cactusBlock_exists_strong_orientation r
  exact (isOrientationOf_attachBlockDigraph hor₀ hor₀).isEdgeConnected_two
    (isStronglyConnected_attachBlockDigraph (G := cactusBlock r) hor₀ hsc₀ hsc₀)

/-- `evenCactus r` has undirected diameter `2 * r` whenever `1 ≤ r`. -/
theorem evenCactus_diam {r : ℕ} (hr : 1 ≤ r) : (evenCactus r).diam = 2 * r := by
  have hconn : (evenCactus r).Connected := (evenCactus_isCactus r).1
  have hroot_le : ∀ a : BVert r ⊕ BVertOther r, (evenCactus r).edist (.inl none) a ≤ r := by
    rintro (u | y)
    · exact (Hom.edist_le (evenLeftEmb r).toHom none u).trans (cactusBlock_edist_root_le r u)
    · exact (Hom.edist_le (evenRightEmb r).toHom none (some y)).trans
        (cactusBlock_edist_root_le r (some y))
  have hle : (evenCactus r).diam ≤ 2 * r := by
    refine ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun a b ↦ ?_)
    calc (evenCactus r).edist a b
        ≤ (evenCactus r).edist a (.inl none) + (evenCactus r).edist (.inl none) b :=
          SimpleGraph.edist_triangle
      _ = (evenCactus r).edist (.inl none) a + (evenCactus r).edist (.inl none) b := by
          rw [SimpleGraph.edist_comm]
      _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add (hroot_le a) (hroot_le b)
      _ = ((2 * r : ℕ) : ℕ∞) := by push_cast; ring
  have hge : 2 * r ≤ (evenCactus r).diam := by
    obtain ⟨x, hx⟩ := cactusBlock_exists_dist_root_eq r
    rcases x with _ | x'
    · simp at hx; omega
    · have hdist : (evenCactus r).dist (evenLeftEmb r (some x'))
          (evenRightEmb r (some x')) = 2 * r := by
        rw [dist_eq_add_of_mem_not_mem hconn (evenLeftEmb_range_boundary r) ⟨some x', rfl⟩
          (evenRightEmb_some_notMem_range_evenLeftEmb r x')]
        have h1 : (evenCactus r).dist (evenLeftEmb r (some x')) (evenLeftEmb r none) = r := by
          rw [dist_emb_eq_of_single_boundary (evenLeftEmb r) none (evenLeftEmb_range_boundary r),
            SimpleGraph.dist_comm, hx]
        have h2 : (evenCactus r).dist (evenRightEmb r none) (evenRightEmb r (some x')) = r := by
          rw [dist_emb_eq_of_single_boundary (evenRightEmb r) none
            (evenRightEmb_range_boundary r), hx]
        rw [h1, evenLeftEmb_none, h2]; ring
      exact hdist ▸ SimpleGraph.dist_le_diam hconn.ediam_ne_top
  exact le_antisymm hle hge

/-- `evenCactus r` has oriented diameter `2 * r * (r + 1)` whenever `1 ≤ r`. -/
theorem evenCactus_orientedDiam {r : ℕ} (hr : 1 ≤ r) :
    (evenCactus r).orientedDiam = 2 * r * (r + 1) := by
  have hbr : (evenCactus r).IsEdgeConnected 2 := evenCactus_isEdgeConnected_two r
  have hle : (evenCactus r).orientedDiam ≤ 2 * r * (r + 1) := by
    obtain ⟨D₀, hor₀, hsc₀⟩ := cactusBlock_exists_strong_orientation r
    let D := attachBlockDigraph D₀ none r D₀
    have hor : D.IsOrientationOf (evenCactus r) := isOrientationOf_attachBlockDigraph hor₀ hor₀
    have hsc : D.IsStronglyConnected :=
      isStronglyConnected_attachBlockDigraph (G := cactusBlock r) hor₀ hsc₀ hsc₀
    have hto : ∀ a : BVert r ⊕ BVertOther r, D.dist a (.inl none) ≤ r * (r + 1) := by
      rintro (u | x)
      · exact (digraph_dist_le_of_adj_map (evenLeftEmb r) (fun h ↦ h) hsc₀ hsc u none).trans
          (cactusBlock_strong_orientation_dist_to_root_le r hor₀ hsc₀ u)
      · exact (digraph_dist_le_of_adj_map (evenRightEmb r)
          (attachBlockDigraph_right_adj hor₀) hsc₀ hsc (some x) none).trans
          (cactusBlock_strong_orientation_dist_to_root_le r hor₀ hsc₀ (some x))
    have hfrom : ∀ b : BVert r ⊕ BVertOther r, D.dist (.inl none) b ≤ r * (r + 1) := by
      rintro (v | y)
      · exact (digraph_dist_le_of_adj_map (evenLeftEmb r) (fun h ↦ h) hsc₀ hsc none v).trans
          (cactusBlock_strong_orientation_dist_from_root_le r hor₀ hsc₀ v)
      · exact (digraph_dist_le_of_adj_map (evenRightEmb r)
          (attachBlockDigraph_right_adj hor₀) hsc₀ hsc none (some y)).trans
          (cactusBlock_strong_orientation_dist_from_root_le r hor₀ hsc₀ (some y))
    have hdiam_le : D.diam ≤ 2 * r * (r + 1) := by
      rw [hsc.diam_le_iff]; intro a b
      calc D.dist a b ≤ D.dist a (.inl none) + D.dist (.inl none) b := hsc.dist_triangle _ _ _
        _ ≤ r * (r + 1) + r * (r + 1) := add_le_add (hto a) (hfrom b)
        _ = 2 * r * (r + 1) := by ring
    exact (hbr.orientedDiam_le_diam_of_isOrientationOf hor hsc).trans hdiam_le
  have hge : 2 * r * (r + 1) ≤ (evenCactus r).orientedDiam := by
    obtain ⟨D, hor, hsc, hdiam, _⟩ := hbr.exists_isOrientationOf_diam_eq_orientedDiam
    let D_L := comapDigraph D (evenLeftEmb r); let D_R := comapDigraph D (evenRightEmb r)
    obtain ⟨hsc_L, hdist_L⟩ := isStronglyConnected_and_dist_comapDigraph_of_single_boundary
      (evenLeftEmb r) hor hsc none (evenLeftEmb_range_boundary r)
    obtain ⟨hsc_R, hdist_R⟩ := isStronglyConnected_and_dist_comapDigraph_of_single_boundary
      (evenRightEmb r) hor hsc none (evenRightEmb_range_boundary r)
    obtain ⟨x, hx⟩ := cactusBlock_strong_orientation_exists_dist_to_root_eq r
      (isOrientationOf_comapDigraph (evenLeftEmb r) hor) hsc_L
    obtain ⟨y, hy⟩ := cactusBlock_strong_orientation_exists_dist_from_root_eq r
      (isOrientationOf_comapDigraph (evenRightEmb r) hor) hsc_R
    rcases y with _ | y'
    · simp at hy; nlinarith
    · have hdist : D.dist (evenLeftEmb r x) (evenRightEmb r (some y')) = 2 * r * (r + 1) := by
        rw [digraph_dist_eq_add_of_mem_not_mem hor hsc (evenLeftEmb_range_boundary r) ⟨x, rfl⟩
            (evenRightEmb_some_notMem_range_evenLeftEmb r y'),
          hdist_L, evenLeftEmb_none, hdist_R, hx, hy]; ring
      exact hdist ▸ hdiam ▸ hsc.dist_le_diam _ _
  exact le_antisymm hle hge

end EvenCactus

section OddCactus

/-! ### Odd-Diameter Cactus (`d = 2 * r + 1`, `r ≥ 0`) -/

/-- Intermediate attachment of one `B_r` copy at vertex `0` of a `(2r+3)`-cycle. -/
def oddCactusHalf (r : ℕ) : SimpleGraph (Fin (2 * r + 3) ⊕ BVertOther r) :=
  attachGraph (cycleGraph (2 * r + 3)) (0 : Fin (2 * r + 3)) (blockNbr r) (blockBody r)

/-- Definitional unfolding of `oddCactusHalf`. -/
theorem oddCactusHalf_def (r : ℕ) :
    oddCactusHalf r =
      attachGraph (cycleGraph (2 * r + 3)) (0 : Fin (2 * r + 3)) (blockNbr r) (blockBody r) := by
  rw [oddCactusHalf]

/-- Odd-diameter cactus `G_{2r+1}` obtained by attaching two copies of `B_r` at adjacent vertices
`0` and `1` of a `(2r+3)`-cycle. -/
def oddCactus (r : ℕ) : SimpleGraph ((Fin (2 * r + 3) ⊕ BVertOther r) ⊕ BVertOther r) :=
  attachGraph (oddCactusHalf r) (Sum.inl 1) (blockNbr r) (blockBody r)

/-- Definitional unfolding of `oddCactus`. -/
theorem oddCactus_def (r : ℕ) :
    oddCactus r = attachGraph (oddCactusHalf r) (Sum.inl 1) (blockNbr r) (blockBody r) := by
  rw [oddCactus]

/-- Canonical embedding of the central `(2r+3)`-cycle into `oddCactus r`. -/
def oddCycEmb (r : ℕ) : cycleGraph (2 * r + 3) ↪g oddCactus r :=
  (attachGraphInlEmb (cycleGraph (2 * r + 3)) 0 (blockNbr r) (blockBody r)).trans
    (attachGraphInlEmb (oddCactusHalf r) (.inl 1) (blockNbr r) (blockBody r))

/-- Value of `oddCycEmb r` at `k`. -/
@[simp] theorem oddCycEmb_apply (r : ℕ) (k : Fin (2 * r + 3)) :
    oddCycEmb r k = Sum.inl (Sum.inl k) := by rw [oddCycEmb]; rfl

/-- Canonical embedding of the left `B_r` copy into `oddCactus r`, rooted at `0`. -/
def oddLeftEmb (r : ℕ) : cactusBlock r ↪g oddCactus r :=
  (attachBlockEmb (cycleGraph (2 * r + 3)) 0 r).trans
    (attachGraphInlEmb (oddCactusHalf r) (.inl 1) (blockNbr r) (blockBody r))

/-- Value of `oddLeftEmb r` at `none`. -/
@[simp] theorem oddLeftEmb_apply_none (r : ℕ) :
    oddLeftEmb r none = Sum.inl (Sum.inl 0) := by rw [oddLeftEmb]; rfl

/-- Value of `oddLeftEmb r` at `some x`. -/
@[simp] theorem oddLeftEmb_apply_some (r : ℕ) (x : BVertOther r) :
    oddLeftEmb r (some x) = Sum.inl (Sum.inr x) := by rw [oddLeftEmb]; rfl

/-- Canonical embedding of the right `B_r` copy into `oddCactus r`, rooted at `1`. -/
def oddRightEmb (r : ℕ) : cactusBlock r ↪g oddCactus r :=
  attachBlockEmb (oddCactusHalf r) (.inl 1) r

/-- Value of `oddRightEmb r` at `none`. -/
@[simp] theorem oddRightEmb_apply_none (r : ℕ) :
    oddRightEmb r none = Sum.inl (Sum.inl 1) := by rw [oddRightEmb]; rfl

/-- Value of `oddRightEmb r` at `some y`. -/
@[simp] theorem oddRightEmb_apply_some (r : ℕ) (y : BVertOther r) :
    oddRightEmb r (some y) = Sum.inr y := by rw [oddRightEmb]; rfl

private lemma oddLeftEmb_range_boundary (r : ℕ) :
    ∀ u ∈ Set.range (oddLeftEmb r), ∀ w ∉ Set.range (oddLeftEmb r),
      (oddCactus r).Adj u w → u = oddLeftEmb r none := by
  rintro u ⟨_ | x, rfl⟩ w hw hadj
  · rfl
  · rw [oddLeftEmb_apply_some] at hadj
    rcases w with (k | y) | y
    · rw [oddCactus_def, attachGraph_adj_inl_inl, oddCactusHalf_def,
        attachGraph_adj_inr_inl] at hadj
      exact absurd (hadj.1 ▸ ⟨none, by simp⟩) hw
    · exact absurd ⟨some y, by simp⟩ hw
    · rw [oddCactus_def, attachGraph_adj_inl_inr] at hadj; cases hadj.1

private lemma oddRightEmb_range_boundary (r : ℕ) :
    ∀ u ∈ Set.range (oddRightEmb r), ∀ w ∉ Set.range (oddRightEmb r),
      (oddCactus r).Adj u w → u = oddRightEmb r none :=
  attachBlockEmb_range_boundary (oddCactusHalf r) (.inl 1) r

private lemma oddRightEmb_notMem_range_oddLeftEmb (r : ℕ) (y : BVert r) :
    oddRightEmb r y ∉ Set.range (oddLeftEmb r) := by
  rintro ⟨_ | x, hx⟩ <;> rcases y with _ | y' <;> simp at hx

private lemma oddCycEmb_zero_notMem_range_oddRightEmb (r : ℕ) :
    oddCycEmb r 0 ∉ Set.range (oddRightEmb r) := by rintro ⟨_ | y, hy⟩ <;> simp at hy

private lemma oddCycEmb_one_notMem_range_oddLeftEmb (r : ℕ) :
    oddCycEmb r 1 ∉ Set.range (oddLeftEmb r) := by rintro ⟨_ | x, hx⟩ <;> simp at hx

/-- Vertices of `oddCactus r` outside the non-root vertices of the left `B_r` copy. -/
def oddNonLeftSet (r : ℕ) : Set ((Fin (2 * r + 3) ⊕ BVertOther r) ⊕ BVertOther r) :=
  {v | ∀ x : BVertOther r, v ≠ Sum.inl (Sum.inr x)}

/-- Definitional unfolding of `oddNonLeftSet`. -/
theorem oddNonLeftSet_def (r : ℕ) :
    oddNonLeftSet r = {v | ∀ x : BVertOther r, v ≠ Sum.inl (Sum.inr x)} := by rw [oddNonLeftSet]

/-- Membership characterization for `oddNonLeftSet`. -/
@[simp, grind =]
theorem mem_oddNonLeftSet_iff {r : ℕ}
    {v : (Fin (2 * r + 3) ⊕ BVertOther r) ⊕ BVertOther r} :
    v ∈ oddNonLeftSet r ↔ ∀ x : BVertOther r, v ≠ Sum.inl (Sum.inr x) := by
  rw [oddNonLeftSet_def]; rfl

/-- Vertices of `oddCactus r` outside the non-root vertices of the right `B_r` copy. -/
def oddNonRightSet (r : ℕ) : Set ((Fin (2 * r + 3) ⊕ BVertOther r) ⊕ BVertOther r) :=
  {v | ∀ y : BVertOther r, v ≠ Sum.inr y}

/-- Definitional unfolding of `oddNonRightSet`. -/
theorem oddNonRightSet_def (r : ℕ) :
    oddNonRightSet r = {v | ∀ y : BVertOther r, v ≠ Sum.inr y} := by rw [oddNonRightSet]

/-- Membership characterization for `oddNonRightSet`. -/
@[simp, grind =]
theorem mem_oddNonRightSet_iff {r : ℕ}
    {v : (Fin (2 * r + 3) ⊕ BVertOther r) ⊕ BVertOther r} :
    v ∈ oddNonRightSet r ↔ ∀ y : BVertOther r, v ≠ Sum.inr y := by
  rw [oddNonRightSet_def]; rfl

private lemma range_oddCycEmb_eq_inter (r : ℕ) :
    Set.range (oddCycEmb r) = oddNonLeftSet r ∩ oddNonRightSet r := by
  ext v
  simp only [Set.mem_range, Set.mem_inter_iff, mem_oddNonLeftSet_iff, mem_oddNonRightSet_iff]
  constructor
  · rintro ⟨k, rfl⟩; refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_⟩ <;> simp at h
  · rintro ⟨hL, hR⟩; rcases v with (k | x) | y
    · exact ⟨k, rfl⟩
    · exact (hL x rfl).elim
    · exact (hR y rfl).elim

private lemma oddNonLeftSet_boundary (r : ℕ) :
    ∀ u ∈ oddNonLeftSet r, ∀ w ∉ oddNonLeftSet r,
      (oddCactus r).Adj u w → u = oddCycEmb r 0 := by
  intro u hu w hw hadj
  simp only [mem_oddNonLeftSet_iff, not_forall, not_not] at hu hw
  obtain ⟨y, rfl⟩ := hw
  rcases u with (k | x) | x
  · rw [oddCactus_def, attachGraph_adj_inl_inl, oddCactusHalf_def, attachGraph_adj_inl_inr] at hadj
    rw [hadj.1]; rfl
  · exact (hu x rfl).elim
  · rw [oddCactus_def, attachGraph_adj_inr_inl] at hadj; cases hadj.1

private lemma oddNonRightSet_boundary (r : ℕ) :
    ∀ u ∈ oddNonRightSet r, ∀ w ∉ oddNonRightSet r,
      (oddCactus r).Adj u w → u = oddCycEmb r 1 := by
  intro u hu w hw hadj
  simp only [mem_oddNonRightSet_iff, not_forall, not_not] at hu hw
  obtain ⟨y, rfl⟩ := hw
  rcases u with (k | x) | x
  · rw [oddCactus_def, attachGraph_adj_inl_inr] at hadj; rw [Sum.inl.inj hadj.1]; rfl
  · rw [oddCactus_def, attachGraph_adj_inl_inr] at hadj; cases hadj.1
  · exact (hu x rfl).elim

/-- `oddCactus r` is a cactus graph for every `r : ℕ`. -/
theorem oddCactus_isCactus (r : ℕ) : (oddCactus r).IsCactus := by
  have hhalf : (oddCactusHalf r).IsCactus := by
    rw [oddCactusHalf_def]
    exact (isCactus_cycleGraph (by omega)).attachGraph
      ((attachRightBlockIso (cycleGraph (2 * r + 3)) 0 r).isCactus_iff.mp (cactusBlock_isCactus r))
  rw [oddCactus_def]
  exact hhalf.attachGraph
    ((attachRightBlockIso (oddCactusHalf r) (.inl 1) r).isCactus_iff.mp (cactusBlock_isCactus r))

private def cycleFwdDigraph (n : ℕ) [NeZero n] : Digraph (Fin n) where
  Adj j k := k = j + 1

private lemma isOrientationOf_cycleFwdDigraph {n : ℕ} (hn : 3 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    (cycleFwdDigraph n).IsOrientationOf (cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  have h2ne0 : (1 + 1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    have h1 : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
    rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv; omega
  refine isOrientationOf_mk (fun j k hjk hkj ↦ h2ne0 ?_) (fun j k ↦ ?_)
  · change k = j + 1 at hjk; change j = k + 1 at hkj
    rw [hjk, add_assoc] at hkj
    exact (add_left_cancel (a := j) (by simpa [add_zero] using hkj.symm)).symm
  · refine ⟨fun h ↦ TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact TauCeti.cycleGraph_adj_add_one hn j
    · exact (TauCeti.cycleGraph_adj_add_one hn k).symm

/-- `oddCactus r` is `2`-edge-connected (bridgeless) for every `r : ℕ`. -/
theorem oddCactus_isEdgeConnected_two (r : ℕ) : (oddCactus r).IsEdgeConnected 2 := by
  obtain ⟨D₀, hor₀, hsc₀⟩ := cactusBlock_exists_strong_orientation r
  let hor_C := isOrientationOf_cycleFwdDigraph (n := 2 * r + 3) (by omega)
  let hsc_C := (cycleGraph_dist_eq_of_forall_adj_add_one hor_C (fun _ ↦ rfl)).1
  exact (isOrientationOf_attachBlockDigraph
      (isOrientationOf_attachBlockDigraph hor_C hor₀) hor₀).isEdgeConnected_two
    (isStronglyConnected_attachBlockDigraph (G := oddCactusHalf r) hor₀
      (isStronglyConnected_attachBlockDigraph (G := cycleGraph (2 * r + 3)) hor₀ hsc_C hsc₀) hsc₀)

/-- `oddCactus r` has undirected diameter `2 * r + 1` for every `r : ℕ`. -/
theorem oddCactus_diam (r : ℕ) : (oddCactus r).diam = 2 * r + 1 := by
  have hconn : (oddCactus r).Connected := (oddCactus_isCactus r).1
  have hC_le : ∀ j k : Fin (2 * r + 3),
      (oddCactus r).edist (oddCycEmb r j) (oddCycEmb r k) ≤ ((r + 1 : ℕ) : ℕ∞) := fun j k ↦
    (Hom.edist_le (oddCycEmb r).toHom j k).trans (edist_le_eccent.trans_eq (by
      rw [eccent_cycleGraph, show (2 * r + 3) / 2 = r + 1 by omega]))
  have hadj01 : (oddCactus r).edist (oddCycEmb r 0) (oddCycEmb r 1) ≤ 1 := by
    refine (Hom.edist_le (oddCycEmb r).toHom 0 1).trans (edist_eq_one_iff_adj.mpr ?_).le
    simpa using TauCeti.cycleGraph_adj_add_one (m := 2 * r + 3) (by omega) 0
  have hL_le : ∀ x : BVertOther r,
      (oddCactus r).edist (oddLeftEmb r (some x)) (oddCycEmb r 0) ≤ r := fun x ↦ by
    rw [oddCycEmb_apply, ← oddLeftEmb_apply_none r, SimpleGraph.edist_comm]
    exact (Hom.edist_le (oddLeftEmb r).toHom none (some x)).trans
      (cactusBlock_edist_root_le r (some x))
  have hR_le : ∀ y : BVertOther r,
      (oddCactus r).edist (oddRightEmb r (some y)) (oddCycEmb r 1) ≤ r := fun y ↦ by
    rw [oddCycEmb_apply, ← oddRightEmb_apply_none r, SimpleGraph.edist_comm]
    exact (Hom.edist_le (oddRightEmb r).toHom none (some y)).trans
      (cactusBlock_edist_root_le r (some y))
  have hle : (oddCactus r).diam ≤ 2 * r + 1 := by
    refine ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun a b ↦ ?_)
    have htri (da djk db : ℕ) (j k : Fin (2 * r + 3))
        (ha : (oddCactus r).edist a (oddCycEmb r j) ≤ da)
        (hjk : (oddCactus r).edist (oddCycEmb r j) (oddCycEmb r k) ≤ djk)
        (hb : (oddCactus r).edist (oddCycEmb r k) b ≤ db) (hsum : da + djk + db ≤ 2 * r + 1) :
        (oddCactus r).edist a b ≤ ((2 * r + 1 : ℕ) : ℕ∞) :=
      (SimpleGraph.edist_triangle.trans (add_le_add_right SimpleGraph.edist_triangle _)).trans
        ((add_le_add ha (add_le_add hjk hb)).trans (by norm_cast; omega))
    rcases a with (j | x) | x <;> rcases b with (k | y) | y
    · exact (hC_le j k).trans (by norm_cast; omega)
    · exact htri 0 (r + 1) r j 0 (by simp) (hC_le j 0)
        (by rw [SimpleGraph.edist_comm]; exact hL_le y) (by omega)
    · exact htri 0 (r + 1) r j 1 (by simp) (hC_le j 1)
        (by rw [SimpleGraph.edist_comm]; exact hR_le y) (by omega)
    · exact htri r (r + 1) 0 0 k (hL_le x) (hC_le 0 k) (by simp) (by omega)
    · exact htri r 0 r 0 0 (hL_le x) (by simp)
        (by rw [SimpleGraph.edist_comm]; exact hL_le y) (by omega)
    · exact htri r 1 r 0 1 (hL_le x) hadj01
        (by rw [SimpleGraph.edist_comm]; exact hR_le y) (by omega)
    · exact htri r (r + 1) 0 1 k (hR_le x) (hC_le 1 k) (by simp) (by omega)
    · exact htri r 1 r 1 0 (hR_le x) (by rw [SimpleGraph.edist_comm]; exact hadj01)
        (by rw [SimpleGraph.edist_comm]; exact hL_le y) (by omega)
    · exact htri r 0 r 1 1 (hR_le x) (by simp)
        (by rw [SimpleGraph.edist_comm]; exact hR_le y) (by omega)
  have hge : 2 * r + 1 ≤ (oddCactus r).diam := by
    obtain ⟨x, hx⟩ := cactusBlock_exists_dist_root_eq r
    have h01 : (oddCactus r).dist (oddCycEmb r 0) (oddCycEmb r 1) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr
        ((oddCycEmb r).map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) 0))
    have hdist : (oddCactus r).dist (oddLeftEmb r x) (oddRightEmb r x) = 2 * r + 1 := by
      rw [dist_eq_add_of_mem_not_mem hconn (oddLeftEmb_range_boundary r) ⟨x, rfl⟩
          (oddRightEmb_notMem_range_oddLeftEmb r x),
        oddLeftEmb_apply_none, ← oddCycEmb_apply r 0,
        dist_eq_add_of_not_mem_mem hconn (oddRightEmb_range_boundary r)
          (oddCycEmb_zero_notMem_range_oddRightEmb r) ⟨x, rfl⟩,
        oddRightEmb_apply_none, ← oddCycEmb_apply r 1]
      have hL : (oddCactus r).dist (oddLeftEmb r x) (oddCycEmb r 0) = r := by
        rw [oddCycEmb_apply, ← oddLeftEmb_apply_none r,
          dist_emb_eq_of_single_boundary (oddLeftEmb r) none (oddLeftEmb_range_boundary r),
          SimpleGraph.dist_comm, hx]
      have hR : (oddCactus r).dist (oddCycEmb r 1) (oddRightEmb r x) = r := by
        rw [oddCycEmb_apply, ← oddRightEmb_apply_none r,
          dist_emb_eq_of_single_boundary (oddRightEmb r) none (oddRightEmb_range_boundary r), hx]
      rw [hL, h01, hR]; ring
    exact hdist ▸ SimpleGraph.dist_le_diam hconn.ediam_ne_top
  exact le_antisymm hle hge

/-- `oddCactus r` has oriented diameter `2 * (r + 1) ^ 2` for every `r : ℕ`. -/
theorem oddCactus_orientedDiam (r : ℕ) : (oddCactus r).orientedDiam = 2 * (r + 1) ^ 2 := by
  have hbr : (oddCactus r).IsEdgeConnected 2 := oddCactus_isEdgeConnected_two r
  have hle : (oddCactus r).orientedDiam ≤ 2 * (r + 1) ^ 2 := by
    obtain ⟨D₀, hor₀, hsc₀⟩ := cactusBlock_exists_strong_orientation r
    let hor_C := isOrientationOf_cycleFwdDigraph (n := 2 * r + 3) (by omega)
    obtain ⟨hsc_C, hdist_C⟩ := cycleGraph_dist_eq_of_forall_adj_add_one hor_C (fun _ ↦ rfl)
    let D_half := attachBlockDigraph (cycleFwdDigraph (2 * r + 3)) 0 r D₀
    have hor_half : D_half.IsOrientationOf (oddCactusHalf r) :=
      isOrientationOf_attachBlockDigraph hor_C hor₀
    have hsc_half : D_half.IsStronglyConnected :=
      isStronglyConnected_attachBlockDigraph (G := cycleGraph (2 * r + 3)) (v₀ := 0)
        hor₀ hsc_C hsc₀
    let D := attachBlockDigraph D_half (.inl 1) r D₀
    have hor : D.IsOrientationOf (oddCactus r) := isOrientationOf_attachBlockDigraph hor_half hor₀
    have hsc : D.IsStronglyConnected :=
      isStronglyConnected_attachBlockDigraph (G := oddCactusHalf r) (v₀ := .inl 1)
        hor₀ hsc_half hsc₀
    have hcyc : ∀ j k : Fin (2 * r + 3), D.dist (oddCycEmb r j) (oddCycEmb r k) ≤ 2 * r + 2 :=
      fun j k ↦ (digraph_dist_le_of_adj_map (oddCycEmb r) (fun h ↦ h) hsc_C hsc j k).trans
        (by rw [hdist_C j k]; exact Nat.le_sub_one_of_lt (k - j).isLt)
    have hto : ∀ a, ∃ j : Fin (2 * r + 3), D.dist a (oddCycEmb r j) ≤ r * (r + 1) := by
      rintro ((j | x) | y)
      · exact ⟨j, by simp⟩
      · exact ⟨0, (digraph_dist_le_of_adj_map (oddLeftEmb r)
          (fun h ↦ attachBlockDigraph_right_adj hor₀ h) hsc₀ hsc (some x) none).trans
          (cactusBlock_strong_orientation_dist_to_root_le r hor₀ hsc₀ (some x))⟩
      · exact ⟨1, (digraph_dist_le_of_adj_map (oddRightEmb r)
          (attachBlockDigraph_right_adj hor₀) hsc₀ hsc (some y) none).trans
          (cactusBlock_strong_orientation_dist_to_root_le r hor₀ hsc₀ (some y))⟩
    have hfrom : ∀ b, ∃ k : Fin (2 * r + 3), D.dist (oddCycEmb r k) b ≤ r * (r + 1) := by
      rintro ((k | x) | y)
      · exact ⟨k, by simp⟩
      · exact ⟨0, (digraph_dist_le_of_adj_map (oddLeftEmb r)
          (fun h ↦ attachBlockDigraph_right_adj hor₀ h) hsc₀ hsc none (some x)).trans
          (cactusBlock_strong_orientation_dist_from_root_le r hor₀ hsc₀ (some x))⟩
      · exact ⟨1, (digraph_dist_le_of_adj_map (oddRightEmb r)
          (attachBlockDigraph_right_adj hor₀) hsc₀ hsc none (some y)).trans
          (cactusBlock_strong_orientation_dist_from_root_le r hor₀ hsc₀ (some y))⟩
    have hdiam_le : D.diam ≤ 2 * (r + 1) ^ 2 := by
      rw [hsc.diam_le_iff]; intro a b
      obtain ⟨j, hj⟩ := hto a; obtain ⟨k, hk⟩ := hfrom b
      calc D.dist a b
          ≤ D.dist a (oddCycEmb r j) +
              (D.dist (oddCycEmb r j) (oddCycEmb r k) + D.dist (oddCycEmb r k) b) :=
            (hsc.dist_triangle _ _ _).trans (add_le_add_right (hsc.dist_triangle _ _ _) _)
        _ ≤ r * (r + 1) + ((2 * r + 2) + r * (r + 1)) :=
            add_le_add hj (add_le_add (hcyc j k) hk)
        _ = 2 * (r + 1) ^ 2 := by ring
    exact (hbr.orientedDiam_le_diam_of_isOrientationOf hor hsc).trans hdiam_le
  have hge : 2 * (r + 1) ^ 2 ≤ (oddCactus r).orientedDiam := by
    obtain ⟨D, hor, hsc, hdiam, _⟩ := hbr.exists_isOrientationOf_diam_eq_orientedDiam
    let D_L := comapDigraph D (oddLeftEmb r); let D_R := comapDigraph D (oddRightEmb r)
    let D_C := comapDigraph D (oddCycEmb r)
    obtain ⟨hsc_L, hdist_L⟩ := isStronglyConnected_and_dist_comapDigraph_of_single_boundary
      (oddLeftEmb r) hor hsc none (oddLeftEmb_range_boundary r)
    obtain ⟨hsc_R, hdist_R⟩ := isStronglyConnected_and_dist_comapDigraph_of_single_boundary
      (oddRightEmb r) hor hsc none (oddRightEmb_range_boundary r)
    obtain ⟨hsc_C, hdist_C⟩ := isStronglyConnected_and_dist_comapDigraph_of_two_boundaries
      (oddCycEmb r) hor hsc (range_oddCycEmb_eq_inter r) (z₁ := oddCycEmb r 0)
      (by simp) (oddNonLeftSet_boundary r) 1 (oddNonRightSet_boundary r)
    have hadj01 : (cycleGraph (2 * r + 3)).Adj 0 1 := by
      simpa using TauCeti.cycleGraph_adj_add_one (m := 2 * r + 3) (by omega) 0
    rcases cycleGraph_strong_orientation_adj_dist (by omega)
        (isOrientationOf_comapDigraph (oddCycEmb r) hor) hsc_C hadj01 with
      ⟨_, h10⟩ | ⟨h01, _⟩
    · obtain ⟨y, hy⟩ := cactusBlock_strong_orientation_exists_dist_to_root_eq r
        (isOrientationOf_comapDigraph (oddRightEmb r) hor) hsc_R
      obtain ⟨x, hx⟩ := cactusBlock_strong_orientation_exists_dist_from_root_eq r
        (isOrientationOf_comapDigraph (oddLeftEmb r) hor) hsc_L
      have hnot_mem : oddLeftEmb r x ∉ Set.range (oddRightEmb r) := by
        rintro ⟨z, hz⟩; exact oddRightEmb_notMem_range_oddLeftEmb r z ⟨x, hz.symm⟩
      have hdist : D.dist (oddRightEmb r y) (oddLeftEmb r x) = 2 * (r + 1) ^ 2 := by
        rw [digraph_dist_eq_add_of_mem_not_mem hor hsc (oddRightEmb_range_boundary r)
            ⟨y, rfl⟩ hnot_mem, oddRightEmb_apply_none, ← oddCycEmb_apply r 1,
          digraph_dist_eq_add_of_not_mem_mem hor hsc (oddLeftEmb_range_boundary r)
            (oddCycEmb_one_notMem_range_oddLeftEmb r) ⟨x, rfl⟩,
          oddLeftEmb_apply_none, ← oddCycEmb_apply r 0,
          show D.dist (oddRightEmb r y) (oddCycEmb r 1) = D_R.dist y none by
            rw [oddCycEmb_apply, ← oddRightEmb_apply_none r, hdist_R],
          show D.dist (oddCycEmb r 0) (oddLeftEmb r x) = D_L.dist none x by
            rw [oddCycEmb_apply, ← oddLeftEmb_apply_none r, hdist_L],
          hdist_C, hy, hx, h10, show (2 * r + 3) - 1 = 2 * r + 2 from rfl]; ring
      exact hdist ▸ hdiam ▸ hsc.dist_le_diam _ _
    · obtain ⟨x, hx⟩ := cactusBlock_strong_orientation_exists_dist_to_root_eq r
        (isOrientationOf_comapDigraph (oddLeftEmb r) hor) hsc_L
      obtain ⟨y, hy⟩ := cactusBlock_strong_orientation_exists_dist_from_root_eq r
        (isOrientationOf_comapDigraph (oddRightEmb r) hor) hsc_R
      have hdist : D.dist (oddLeftEmb r x) (oddRightEmb r y) = 2 * (r + 1) ^ 2 := by
        rw [digraph_dist_eq_add_of_mem_not_mem hor hsc (oddLeftEmb_range_boundary r)
            ⟨x, rfl⟩ (oddRightEmb_notMem_range_oddLeftEmb r y),
          oddLeftEmb_apply_none, ← oddCycEmb_apply r 0,
          digraph_dist_eq_add_of_not_mem_mem hor hsc (oddRightEmb_range_boundary r)
            (oddCycEmb_zero_notMem_range_oddRightEmb r) ⟨y, rfl⟩,
          oddRightEmb_apply_none, ← oddCycEmb_apply r 1,
          show D.dist (oddLeftEmb r x) (oddCycEmb r 0) = D_L.dist x none by
            rw [oddCycEmb_apply, ← oddLeftEmb_apply_none r, hdist_L],
          show D.dist (oddCycEmb r 1) (oddRightEmb r y) = D_R.dist none y by
            rw [oddCycEmb_apply, ← oddRightEmb_apply_none r, hdist_R],
          hdist_C, hx, hy, h01, show (2 * r + 3) - 1 = 2 * r + 2 from rfl]; ring
      exact hdist ▸ hdiam ▸ hsc.dist_le_diam _ _
  exact le_antisymm hle hge

end OddCactus

section PropositionLower

/-! ### Proposition `prop:lower` -/

private lemma pack_lower_bound {V : Type*} [Finite V] {d : ℕ} (G₀ : SimpleGraph V)
    (hc : G₀.IsCactus) (hb : G₀.IsEdgeConnected 2) (hd' : G₀.diam = d)
    (ho : G₀.orientedDiam = (d + 1) ^ 2 / 2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsCactus ∧ G.IsEdgeConnected 2 ∧ G.diam = d ∧ G.orientedDiam = (d + 1) ^ 2 / 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let φ : G₀ ≃g G₀.map e := SimpleGraph.Iso.map e G₀
  refine ⟨Fintype.card V, G₀.map e, φ.isCactus_iff.mpr hc, ?_, φ.diam_eq.trans hd',
    φ.orientedDiam_eq.symm.trans ho⟩
  rw [← SimpleGraph.orientedEdiam_ne_top_iff, ← φ.orientedEdiam_eq,
    SimpleGraph.orientedEdiam_ne_top_iff]
  exact hb

/-- **Sharpness lower bound (`prop:lower`)**: for every integer `d ≥ 1`, there exists a finite
bridgeless cactus graph `G` of diameter `d` with oriented diameter `(d + 1) ^ 2 / 2`. -/
theorem cactus_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsCactus ∧ G.IsEdgeConnected 2 ∧ G.diam = d ∧ G.orientedDiam = (d + 1) ^ 2 / 2 := by
  rcases Nat.even_or_odd' d with ⟨r, rfl | rfl⟩
  · have hr : 1 ≤ r := by omega
    refine pack_lower_bound (evenCactus r) (evenCactus_isCactus r)
      (evenCactus_isEdgeConnected_two r) (evenCactus_diam hr) ?_
    rw [evenCactus_orientedDiam hr]
    have hsq : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    omega
  · refine pack_lower_bound (oddCactus r) (oddCactus_isCactus r)
      (oddCactus_isEdgeConnected_two r) (oddCactus_diam r) ?_
    rw [oddCactus_orientedDiam r]
    have hsq : (2 * r + 1 + 1) ^ 2 = 2 * (2 * (r + 1) ^ 2) := by ring
    omega

end PropositionLower

section CorollaryAsymptotic

/-! ### Corollary `cor:asymptotic` -/

/-- **Asymptotic sandwich (`cor:asymptotic`, 1)**: for every integer `d ≥ 1`,
`(d + 1) ^ 2 / 2 ≤ maxOrientedDiam d` and `(maxOrientedDiam d : ℝ) ≤ (1 / 2) * d ^ 2 + 7 * d`. -/
theorem asymptotic_maxOrientedDiam_bounds {d : ℕ} (hd : 1 ≤ d) :
    (d + 1) ^ 2 / 2 ≤ maxOrientedDiam d ∧
      (maxOrientedDiam d : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 + 7 * (d : ℝ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, G, hG_cac, hG_br, hG_diam, hG_od⟩ := cactus_lower_bound hd
    have hmem : G.orientedDiam ∈ maxOrientedDiamSet d :=
      mem_maxOrientedDiamSet_iff.mpr ⟨n, G, hG_cac.1, hG_br, hG_diam, rfl⟩
    rw [maxOrientedDiam_def, ← hG_od]
    exact le_csSup (bddAbove_maxOrientedDiamSet hd) hmem
  · linarith [maxOrientedDiam_le_quadratic hd]

/-- **Asymptotic linear error term (`cor:asymptotic`, 2)**:
`f(d) - (1 / 2) * d ^ 2 = O(d)` as `d → ∞`. -/
theorem asymptotic_maxOrientedDiam_isBigO :
    (fun d : ℕ ↦ (maxOrientedDiam d : ℝ) - (1 / 2 : ℝ) * (d : ℝ) ^ 2) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
  obtain ⟨hlow, hupp⟩ := asymptotic_maxOrientedDiam_bounds hd
  have hsq : d ^ 2 ≤ 2 * ((d + 1) ^ 2 / 2) := by
    have h1 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
    omega
  have hlow_real : (1 / 2 : ℝ) * (d : ℝ) ^ 2 ≤ (maxOrientedDiam d : ℝ) := by
    have h2 : ((d ^ 2 : ℕ) : ℝ) ≤ ((2 * maxOrientedDiam d : ℕ) : ℝ) := by
      exact_mod_cast hsq.trans (Nat.mul_le_mul_left 2 hlow)
    push_cast at h2
    linarith
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow_real), Real.norm_of_nonneg hd_nonneg]
  linarith

/-- **Asymptotic leading coefficient (`cor:asymptotic`, 3)**:
`lim_{d → ∞} f(d) / d ^ 2 = 1 / 2`. -/
theorem tendsto_maxOrientedDiam_div_sq :
    Filter.Tendsto (fun d : ℕ ↦ (maxOrientedDiam d : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have h7 : Filter.Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) + 7 / (d : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h0 : Filter.Tendsto (fun d : ℕ ↦ (7 : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun d : ℕ ↦ (d : ℝ)) Filter.atTop Filter.atTop)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h7 ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    obtain ⟨hlow, _⟩ := asymptotic_maxOrientedDiam_bounds hd
    have hsq : d ^ 2 ≤ 2 * ((d + 1) ^ 2 / 2) := by
      have h1 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
      omega
    have hlow_real : (1 / 2 : ℝ) * (d : ℝ) ^ 2 ≤ (maxOrientedDiam d : ℝ) := by
      have h2 : ((d ^ 2 : ℕ) : ℝ) ≤ ((2 * maxOrientedDiam d : ℕ) : ℝ) := by
        exact_mod_cast hsq.trans (Nat.mul_le_mul_left 2 hlow)
      push_cast at h2
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [le_div_iff₀ (sq_pos_of_pos hd_pos)]
    exact hlow_real
  · refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    obtain ⟨_, hupp⟩ := asymptotic_maxOrientedDiam_bounds hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdiv : (maxOrientedDiam d : ℝ) / (d : ℝ) ^ 2 ≤
        ((1 / 2 : ℝ) * (d : ℝ) ^ 2 + 7 * (d : ℝ)) / (d : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hupp (sq_nonneg _)
    refine hdiv.trans_eq ?_
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]

end CorollaryAsymptotic

end Papers.arxiv_2610_04660

end
