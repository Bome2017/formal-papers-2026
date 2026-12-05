module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Lanyanni Zhang, Meiqin Wei, Mark
   Budden, "Gallai-Ramsey Numbers for $\ell$-Connected Graphs", arXiv:2601.13944,
   https://arxiv.org/abs/2601.13944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

/-!
# Core Definitions, Coloring Templates, Connectivity Builders, and Small Rainbow Path Forcing

Foundational definitions and lemmas for Gallai–Ramsey numbers of $\ell$-connected graphs
in Lean with standard axioms.

## Main declarations

- Canonical target graphs: `clawGraph` ($K_{1,3}$), `clawGraphIsoCompleteBipartite`,
  `card_edgeFinset_clawGraph`, and `card_edgeFinset_pathGraph_five`.
- Edge-coloring predicates: `IsExactEdgeLabeling`, `HasMonochromaticCopy`, `HasRainbowCopy`,
  `colorDegree`, `colorIncidentVerts`, `hasRainbowCopy_clawGraph_iff`,
  `hasRainbowCopy_pathGraph_five_iff`, and `hasMonochromaticCopy_of_merge_disjoint_parts`.
- Families and invariants: `HasMonochromaticFamilyCopy`, `vertexConnectedFamily`,
  `vertexConnectedOrderFamily`, `familyRamseyNumber`, `gallaiRamseyNumber`,
  `connectivityRamseyNumber`, `gallaiRamseyConnectivity`, `gallaiRamseyConnectivityOrder`,
  `basicLowerBound`, and Section 1 bounds (`basicLowerBound_le_gallaiRamseyNumber`,
  `gallaiRamseyNumber_le_familyRamseyNumber`,
  `gallaiRamseyNumber_eq_familyRamseyNumber_of_lt_card_edgeFinset`).
- Coloring templates: `IsDominantColor`, `IsDominantColorPartition`, `IsG1Coloring`,
  `IsNearlyMonochromatic`, `IsP5TypeD`, `IsP5TypeE`, `IsP5TypeF`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`:
- Section 1 (lines 84–150): `IsExactEdgeLabeling`, `HasMonochromaticCopy`, `HasRainbowCopy`,
  `colorDegree`, `colorIncidentVerts`, `vertexConnectedFamily`, `familyRamseyNumber`,
  `gallaiRamseyNumber`, `basicLowerBound`, `IsDominantColor`, `IsG1Coloring`, and bounds.
- Section 2 (line 291): `vertexConnectedOrderFamily`, `gallaiRamseyConnectivityOrder`,
  `gallaiRamseyConnectivity_le_gallaiRamseyConnectivityOrder`.

## Formalization Notes

In Section 1 (lines 114–115), the inequalities $\mathrm{gr}_k(G : \mathcal{H}) \le
\mathrm{R}_k(\mathcal{H})$ and $\mathrm{gr}_k(G : \mathcal{H}) = \mathrm{R}_k(\mathcal{H})$
(for $k < |E(G)|$) require that every graph $H \in \mathcal{H}$ have at least $2$ edges;
see `gallaiRamseyNumber_gt_familyRamseyNumber_singleton_completeGraph_two` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Canonical Target Graphs: `K_{1,3}` and `P_5` -/

section TargetGraphs

/-- The claw graph $K_{1,3}$, represented on `Fin 4` with center `0` and three leaves. -/
def clawGraph : SimpleGraph (Fin 4) := SimpleGraph.starGraph (0 : Fin 4)

/-- Definitional unfolding of `clawGraph`. -/
theorem clawGraph_def : clawGraph = SimpleGraph.starGraph (0 : Fin 4) := by rfl

instance : DecidableRel clawGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.starGraph (0 : Fin 4)).Adj)

/-- Adjacency characterization for `clawGraph`. -/
@[simp]
theorem clawGraph_adj {x y : Fin 4} : clawGraph.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0) :=
  SimpleGraph.starGraph_adj

/-- Graph isomorphism between `clawGraph` and `completeBipartiteGraph (Fin 1) (Fin 3)`. -/
def clawGraphIsoCompleteBipartite :
    clawGraph ≃g completeBipartiteGraph (Fin 1) (Fin 3) where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inr 1
    | 3 => Sum.inr 2
  invFun
    | Sum.inl _ => 0
    | Sum.inr j => j.succ
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with i | j
    · fin_cases i; rfl
    · fin_cases j <;> rfl
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> simp [completeBipartiteGraph_adj]

/-- `clawGraph` has exactly `3` edges. -/
theorem card_edgeFinset_clawGraph : clawGraph.edgeFinset.card = 3 := by
  let g : Fin 3 → clawGraph.edgeSet := fun i ↦
    ⟨s(0, i.succ), by simp [(Fin.succ_ne_zero i).symm]⟩
  have hinj : Function.Injective g := fun i j h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h'⟩ | ⟨h', _⟩
    · exact Fin.succ_injective _ h'
    · exact absurd h'.symm (Fin.succ_ne_zero _)
  have hsurj : Function.Surjective g := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.inductionOn with | hf u v =>
    rw [SimpleGraph.mem_edgeSet, clawGraph_adj] at he
    rcases he with ⟨hne, rfl | rfl⟩
    · exact ⟨v.pred hne.symm, Subtype.ext (by simp [g])⟩
    · exact ⟨u.pred hne, Subtype.ext (by simp [g, Sym2.eq_swap])⟩
  rw [SimpleGraph.edgeFinset_card]
  exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm.trans (Fintype.card_fin 3)

/-- `clawGraph` is not the empty graph. -/
theorem clawGraph_ne_bot : clawGraph ≠ ⊥ := fun h ↦ by
  have hadj : clawGraph.Adj 0 1 := by simp
  rw [h] at hadj; exact hadj

/-- Every path graph `SimpleGraph.pathGraph (n + 1)` has `n` edges. -/
theorem card_edgeFinset_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).edgeFinset.card = n := by
  let g : Fin n → (SimpleGraph.pathGraph (n + 1)).edgeSet := fun i ↦
    ⟨s(i.castSucc, i.succ), by simp [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]⟩
  have hinj : Function.Injective g := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective _ h1
    · exfalso
      have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'; omega
  have hsurj : Function.Surjective g := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.inductionOn with | hf u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    rcases he with huv | hvu
    · exact ⟨⟨u.val, by omega⟩,
        Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext huv⟩))⟩
    · exact ⟨⟨v.val, by omega⟩,
        Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext hvu⟩))⟩
  rw [SimpleGraph.edgeFinset_card]
  exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm.trans (Fintype.card_fin n)

/-- `SimpleGraph.pathGraph 5` has exactly `4` edges. -/
theorem card_edgeFinset_pathGraph_five : (SimpleGraph.pathGraph 5).edgeFinset.card = 4 :=
  card_edgeFinset_pathGraph 4

/-- `SimpleGraph.pathGraph 5` is not the empty graph. -/
theorem pathGraph_five_ne_bot : SimpleGraph.pathGraph 5 ≠ ⊥ := fun h ↦ by
  have hadj : (SimpleGraph.pathGraph 5).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  rw [h] at hadj; exact hadj

end TargetGraphs

/-! ### 2. Edge-Coloring Predicates, Degrees, and Incident Vertex Sets -/

section ColoringPredicates

variable {V V' W W' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- An edge labeling `C : G.EdgeLabeling K` is exact if it is surjective onto `K`. -/
def IsExactEdgeLabeling (C : G.EdgeLabeling K) : Prop := Function.Surjective C

/-- Definitional unfolding of `IsExactEdgeLabeling`. -/
theorem isExactEdgeLabeling_def (C : G.EdgeLabeling K) :
    IsExactEdgeLabeling C = Function.Surjective C := by rfl

/-- Characterization of `IsExactEdgeLabeling` as surjectivity onto the color palette. -/
@[simp, grind =]
theorem isExactEdgeLabeling_iff {C : G.EdgeLabeling K} :
    IsExactEdgeLabeling C ↔ Function.Surjective C := by rfl

/-- Vertex-level characterization of exactness on a complete graph. -/
theorem isExactEdgeLabeling_top_iff {C : SimpleGraph.TopEdgeLabeling V K} :
    IsExactEdgeLabeling C ↔ ∀ c : K, ∃ (x y : V) (h : x ≠ y), C.get x y h = c := by
  rw [isExactEdgeLabeling_iff]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨⟨e, he⟩, rfl⟩ := h c
    induction e using Sym2.inductionOn with | hf x y => exact ⟨x, y, he, rfl⟩
  · obtain ⟨x, y, hxy, rfl⟩ := h c; exact ⟨⟨s(x, y), hxy⟩, rfl⟩

/-- An exact edge labeling of `K_V` with finite palette `K` (`|K| ≥ 1`) exists iff
`|K| ≤ |V|.choose 2`. -/
theorem exists_isExactEdgeLabeling_top_iff [Fintype V] [Fintype K] (hK : 1 ≤ Fintype.card K) :
    (∃ C : SimpleGraph.TopEdgeLabeling V K, IsExactEdgeLabeling C) ↔
      Fintype.card K ≤ (Fintype.card V).choose 2 := by
  classical
  rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two, SimpleGraph.edgeFinset_card]
  refine ⟨fun ⟨C, hC⟩ ↦ Fintype.card_le_of_surjective C hC, fun hle ↦ ?_⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  have : Nonempty K := Fintype.card_pos_iff.mp hK
  exact ⟨Function.invFun e, fun c ↦ ⟨e c, Function.leftInverse_invFun e.injective c⟩⟩

/-- Exactness is invariant under a bijection of the color palette. -/
theorem isExactEdgeLabeling_compRight_of_equiv (C : G.EdgeLabeling K) (e : K ≃ K') :
    IsExactEdgeLabeling (C.compRight e) ↔ IsExactEdgeLabeling C := by
  rw [isExactEdgeLabeling_iff, isExactEdgeLabeling_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ e.surjective.comp h⟩
  have hC : C = e.symm ∘ C.compRight e :=
    funext fun ed ↦ (e.symm_apply_apply (C ed)).symm
  rw [hC]; exact e.symm.surjective.comp h

/-- `C : G.EdgeLabeling K` contains a monochromatic copy of `H` if some color class does. -/
def HasMonochromaticCopy (H : SimpleGraph W) (C : G.EdgeLabeling K) : Prop :=
  ∃ i : K, H ⊑ C.labelGraph i

/-- Definitional unfolding of `HasMonochromaticCopy`. -/
theorem hasMonochromaticCopy_def (H : SimpleGraph W) (C : G.EdgeLabeling K) :
    HasMonochromaticCopy H C = (∃ i : K, H ⊑ C.labelGraph i) := by rfl

/-- Characterization of `HasMonochromaticCopy` via color-class containment. -/
@[simp, grind =]
theorem hasMonochromaticCopy_iff {H : SimpleGraph W} {C : G.EdgeLabeling K} :
    HasMonochromaticCopy H C ↔ ∃ i : K, H ⊑ C.labelGraph i := by rfl

/-- Pulling back a monochromatic copy along `g : Copy G G'` yields one in `C`. -/
theorem HasMonochromaticCopy.pullback {H : SimpleGraph W} {C : G'.EdgeLabeling K}
    (g : SimpleGraph.Copy G G') (h : HasMonochromaticCopy H (C.pullback g.toHom)) :
    HasMonochromaticCopy H C := by
  obtain ⟨i, hi⟩ := h; exact ⟨i, hi.trans (g.isContained_labelGraph_pullback C i)⟩

/-- Recoloring preserves monochromatic copies. -/
theorem HasMonochromaticCopy.compRight {H : SimpleGraph W} {C : G.EdgeLabeling K} (f : K → K')
    (h : HasMonochromaticCopy H C) : HasMonochromaticCopy H (C.compRight f) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨f i, hi.mono_right fun x y hxy ↦ ?_⟩
  rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hxy ⊢; exact ⟨hxy.1, congrArg f hxy.2⟩

/-- Monochromatic copies are invariant under target graph isomorphism. -/
theorem hasMonochromaticCopy_congr_target {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') (C : G.EdgeLabeling K) : HasMonochromaticCopy H C ↔ HasMonochromaticCopy H' C :=
  exists_congr fun _ ↦ SimpleGraph.isContained_congr_left e

/-- Monochromatic copies are invariant under a bijection of the color palette. -/
theorem hasMonochromaticCopy_compRight_of_equiv {H : SimpleGraph W} (C : G.EdgeLabeling K)
    (e : K ≃ K') : HasMonochromaticCopy H (C.compRight e) ↔ HasMonochromaticCopy H C := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, ?_⟩, HasMonochromaticCopy.compRight e⟩
  rwa [← SimpleGraph.EdgeLabeling.labelGraph_compRight_of_injective C e.injective (e.symm i),
    e.apply_symm_apply]

/-- `C : G.EdgeLabeling K` contains a rainbow copy of `H` if there is a copy of `H` on whose
edge set `C` is injective. -/
def HasRainbowCopy (H : SimpleGraph W) (C : G.EdgeLabeling K) : Prop :=
  ∃ f : SimpleGraph.Copy H G, Function.Injective (C ∘ f.mapEdgeSet)

/-- Definitional unfolding of `HasRainbowCopy`. -/
theorem hasRainbowCopy_def (H : SimpleGraph W) (C : G.EdgeLabeling K) :
    HasRainbowCopy H C =
      (∃ f : SimpleGraph.Copy H G, Function.Injective (C ∘ f.mapEdgeSet)) := by rfl

/-- Characterization of `HasRainbowCopy` via an edge-injective copy. -/
@[simp, grind =]
theorem hasRainbowCopy_iff {H : SimpleGraph W} {C : G.EdgeLabeling K} :
    HasRainbowCopy H C ↔
      ∃ f : SimpleGraph.Copy H G, Function.Injective (C ∘ f.mapEdgeSet) := by rfl

/-- Pulling back a rainbow copy along `g : Copy G G'` yields a rainbow copy in `C`. -/
theorem HasRainbowCopy.pullback {H : SimpleGraph W} {C : G'.EdgeLabeling K}
    (g : SimpleGraph.Copy G G') (h : HasRainbowCopy H (C.pullback g.toHom)) :
    HasRainbowCopy H C := by
  obtain ⟨f, hf⟩ := h
  refine ⟨g.comp f, fun e₁ e₂ heq ↦ hf ?_⟩
  have hmap (e : H.edgeSet) : g.toHom.mapEdgeSet (f.mapEdgeSet e) = (g.comp f).mapEdgeSet e := by
    rcases e with ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with | hf u v => rfl
  change C (g.toHom.mapEdgeSet (f.mapEdgeSet e₁)) = C (g.toHom.mapEdgeSet (f.mapEdgeSet e₂))
  rw [hmap e₁, hmap e₂]; exact heq

/-- If `C.compRight f` has a rainbow copy of `H`, then `C` already has one. -/
theorem HasRainbowCopy.compRight {H : SimpleGraph W} {C : G.EdgeLabeling K} {f : K → K'}
    (h : HasRainbowCopy H (C.compRight f)) : HasRainbowCopy H C := by
  obtain ⟨g, hg⟩ := h; exact ⟨g, fun _ _ heq ↦ hg (congrArg f heq)⟩

/-- Rainbow copies are invariant under injective palette relabeling. -/
theorem hasRainbowCopy_compRight_of_injective {H : SimpleGraph W} (C : G.EdgeLabeling K)
    {f : K → K'} (hf : Function.Injective f) :
    HasRainbowCopy H (C.compRight f) ↔ HasRainbowCopy H C :=
  ⟨HasRainbowCopy.compRight, fun ⟨g, hg⟩ ↦ ⟨g, fun _ _ heq ↦ hg (hf heq)⟩⟩

/-- Rainbow copies are invariant under target graph isomorphism. -/
theorem hasRainbowCopy_congr_target {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') (C : G.EdgeLabeling K) : HasRainbowCopy H C ↔ HasRainbowCopy H' C := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toCopy, fun x y hxy ↦ ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.comp e.toCopy, fun x y hxy ↦ ?_⟩⟩
  · have hmap (z : H'.edgeSet) : (f.comp e.symm.toCopy).mapEdgeSet z =
        f.mapEdgeSet (e.symm.toCopy.mapEdgeSet z) := by
      rcases z with ⟨ed, hed⟩
      induction ed using Sym2.inductionOn with | hf u v => rfl
    change C ((f.comp e.symm.toCopy).mapEdgeSet x) = C ((f.comp e.symm.toCopy).mapEdgeSet y) at hxy
    rw [hmap x, hmap y] at hxy; exact e.symm.toCopy.mapEdgeSet.injective (hf hxy)
  · have hmap (z : H.edgeSet) : (f.comp e.toCopy).mapEdgeSet z =
        f.mapEdgeSet (e.toCopy.mapEdgeSet z) := by
      rcases z with ⟨ed, hed⟩
      induction ed using Sym2.inductionOn with | hf u v => rfl
    change C ((f.comp e.toCopy).mapEdgeSet x) = C ((f.comp e.toCopy).mapEdgeSet y) at hxy
    rw [hmap x, hmap y] at hxy; exact e.toCopy.mapEdgeSet.injective (hf hxy)

/-- Rainbow copies are invariant under host graph isomorphism. -/
theorem hasRainbowCopy_congr_host {H : SimpleGraph W} (e : G ≃g G') (C : G'.EdgeLabeling K) :
    HasRainbowCopy H (C.pullback e.toHom) ↔ HasRainbowCopy H C := by
  refine ⟨HasRainbowCopy.pullback e.toCopy, fun h ↦ ?_⟩
  have hpull : C = (C.pullback e.toHom).pullback e.symm.toHom :=
    funext fun ⟨ed, hed⟩ ↦ congrArg C (Subtype.ext (by
      induction ed using Sym2.inductionOn with | hf u v =>
      change s(u, v) = s(e (e.symm u), e (e.symm v))
      rw [e.apply_symm_apply, e.apply_symm_apply]))
  rw [hpull] at h; exact h.pullback e.symm.toCopy

/-- No coloring with fewer than `|E(H)|` colors can contain a rainbow copy of `H`. -/
theorem not_hasRainbowCopy_of_card_lt_card_edgeFinset [Fintype K] {H : SimpleGraph W}
    [Fintype H.edgeSet] {C : G.EdgeLabeling K} (hlt : Fintype.card K < H.edgeFinset.card) :
    ¬ HasRainbowCopy H C := by
  rintro ⟨_, hf⟩
  exact hlt.not_ge (by rw [SimpleGraph.edgeFinset_card]; exact Fintype.card_le_of_injective _ hf)

/-- No coloring of a graph on fewer than `|V(H)|` vertices can contain a rainbow copy of `H`. -/
theorem not_hasRainbowCopy_of_card_lt_card [Fintype V] [Fintype W] {H : SimpleGraph W}
    {C : G.EdgeLabeling K} (hlt : Fintype.card V < Fintype.card W) : ¬ HasRainbowCopy H C := by
  rintro ⟨f, _⟩; exact hlt.not_ge (Fintype.card_le_of_embedding f.toEmbedding)

/-- Vertex-level characterization of a rainbow copy of `clawGraph` ($K_{1,3}$) in `K_V`. -/
theorem hasRainbowCopy_clawGraph_iff (C : SimpleGraph.TopEdgeLabeling V K) :
    HasRainbowCopy clawGraph C ↔
      ∃ (x u v w : V) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w),
        u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        C.get x u hxu ≠ C.get x v hxv ∧ C.get x u hxu ≠ C.get x w hxw ∧
        C.get x v hxv ≠ C.get x w hxw := by
  constructor
  · rintro ⟨f, hf⟩
    have hmap (j : Fin 3) :
        C (f.mapEdgeSet ⟨s(0, j.succ), by simp [(Fin.succ_ne_zero j).symm]⟩) =
          C.get (f 0) (f j.succ) (f.injective.ne (Fin.succ_ne_zero j).symm) := rfl
    refine ⟨f 0, f 1, f 2, f 3, f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), ?_, ?_, ?_⟩
    · intro h
      exact absurd (congrArg Subtype.val (hf ((hmap 0).trans (h.trans (hmap 1).symm)))) (by decide)
    · intro h
      exact absurd (congrArg Subtype.val (hf ((hmap 0).trans (h.trans (hmap 2).symm)))) (by decide)
    · intro h
      exact absurd (congrArg Subtype.val (hf ((hmap 1).trans (h.trans (hmap 2).symm)))) (by decide)
  · rintro ⟨x, u, v, w, hxu, hxv, hxw, huv, huw, hvw, hc12, hc13, hc23⟩
    let g : Fin 4 → V := ![x, u, v, w]
    have hginj : Function.Injective g := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [g] at hab <;> tauto
    refine ⟨⟨⟨g, fun {a b} hadj ↦ hginj.ne (clawGraph_adj.mp hadj).1⟩, hginj⟩, ?_⟩
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    induction e₁ using Sym2.inductionOn with | hf a₁ b₁ =>
    induction e₂ using Sym2.inductionOn with | hf a₂ b₂ =>
    have hmem (a b : Fin 4) (hab : clawGraph.Adj a b) :
        (⟨s(a, b), hab⟩ : clawGraph.edgeSet) = ⟨s(0, 1), by simp⟩ ∨
        (⟨s(a, b), hab⟩ : clawGraph.edgeSet) = ⟨s(0, 2), by simp⟩ ∨
        (⟨s(a, b), hab⟩ : clawGraph.edgeSet) = ⟨s(0, 3), by simp⟩ := by
      rw [clawGraph_adj] at hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [Sym2.eq_swap]
    rcases hmem a₁ b₁ he₁ with h₁ | h₁ | h₁ <;> rcases hmem a₂ b₂ he₂ with h₂ | h₂ | h₂ <;>
      first | exact h₁.trans h₂.symm | (exfalso; rw [h₁, h₂] at heq; exact absurd heq (by tauto))

/-- Indexed vertex-level characterization of a rainbow copy of `SimpleGraph.pathGraph 5`. -/
theorem hasRainbowCopy_pathGraph_five_iff_fin (C : SimpleGraph.TopEdgeLabeling V K) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ↔
      ∃ (v : Fin 5 → V) (hv : Function.Injective v),
        Function.Injective fun i : Fin 4 ↦
          C.get (v i.castSucc) (v i.succ) (hv.ne i.castSucc_lt_succ.ne) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, f.injective, fun i j heq ↦ ?_⟩
    have hi : (SimpleGraph.pathGraph 5).Adj i.castSucc i.succ := by simp [SimpleGraph.pathGraph_adj]
    have hj : (SimpleGraph.pathGraph 5).Adj j.castSucc j.succ := by simp [SimpleGraph.pathGraph_adj]
    have hsym := congrArg Subtype.val
      (hf (a₁ := ⟨s(i.castSucc, i.succ), hi⟩) (a₂ := ⟨s(j.castSucc, j.succ), hj⟩) heq)
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective _ h1
    · exfalso
      have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'; omega
  · rintro ⟨v, hv, hcol⟩
    refine ⟨⟨⟨v, fun {a b} hadj ↦ hv.ne ((SimpleGraph.pathGraph 5).ne_of_adj hadj)⟩, hv⟩, ?_⟩
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    induction e₁ using Sym2.inductionOn with | hf a₁ b₁ =>
    induction e₂ using Sym2.inductionOn with | hf a₂ b₂ =>
    have hmem (a b : Fin 5) (hab : s(a, b) ∈ (SimpleGraph.pathGraph 5).edgeSet) :
        ∃ i : Fin 4, (⟨s(a, b), hab⟩ : (SimpleGraph.pathGraph 5).edgeSet) =
          ⟨s(i.castSucc, i.succ), by simp [SimpleGraph.pathGraph_adj]⟩ := by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hab
      rcases hab with hab | hba
      · exact ⟨⟨a.val, by omega⟩,
          Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext hab.symm⟩))⟩
      · exact ⟨⟨b.val, by omega⟩,
          Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hba.symm, Fin.ext rfl⟩))⟩
    obtain ⟨i₁, hi₁⟩ := hmem a₁ b₁ he₁; obtain ⟨i₂, hi₂⟩ := hmem a₂ b₂ he₂
    rw [hi₁, hi₂] at heq ⊢; obtain rfl := hcol heq; rfl

/-- Explicit five-vertex characterization of a rainbow copy of `SimpleGraph.pathGraph 5`. -/
theorem hasRainbowCopy_pathGraph_five_iff (C : SimpleGraph.TopEdgeLabeling V K) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ↔
      ∃ (v₀ v₁ v₂ v₃ v₄ : V) (h₀₁ : v₀ ≠ v₁) (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₃₄ : v₃ ≠ v₄),
        [v₀, v₁, v₂, v₃, v₄].Nodup ∧
        [C.get v₀ v₁ h₀₁, C.get v₁ v₂ h₁₂, C.get v₂ v₃ h₂₃, C.get v₃ v₄ h₃₄].Nodup := by
  rw [hasRainbowCopy_pathGraph_five_iff_fin]
  constructor
  · rintro ⟨v, hv, hcol⟩
    refine ⟨v 0, v 1, v 2, v 3, v 4,
      hv.ne (by decide), hv.ne (by decide), hv.ne (by decide), hv.ne (by decide),
      (List.nodup_map_iff hv).mpr (by decide : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup), ?_⟩
    simpa using (List.nodup_map_iff hcol).mpr (by decide : ([0, 1, 2, 3] : List (Fin 4)).Nodup)
  · rintro ⟨v₀, v₁, v₂, v₃, v₄, _, _, _, _, hvnodup, hcnodup⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hvnodup hcnodup
    let v : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
    have hv : Function.Injective v := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [v] at hab <;> tauto
    refine ⟨v, hv, fun i j heq ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [v] at heq <;> first | rfl | exfalso; tauto

/-- The number of edges of color `i` incident to vertex `x` under `C`. -/
noncomputable def colorDegree [Fintype V] (C : G.EdgeLabeling K) (i : K) (x : V) : ℕ := by
  classical exact (C.labelGraph i).degree x

/-- Definitional unfolding of `colorDegree`. -/
theorem colorDegree_def [Fintype V] (C : G.EdgeLabeling K) (i : K) (x : V) :
    colorDegree C i x = (by classical exact (C.labelGraph i).degree x) := by rfl

/-- The color degrees at a vertex sum to the total degree in `G`. -/
theorem sum_colorDegree_eq_degree [Fintype V] [Fintype K] [DecidableRel G.Adj]
    (C : G.EdgeLabeling K) (x : V) : ∑ i : K, colorDegree C i x = G.degree x := by
  classical
  simp only [colorDegree]
  have hpart : G.neighborFinset x =
      Finset.univ.biUnion fun i : K ↦ (C.labelGraph i).neighborFinset x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      SimpleGraph.EdgeLabeling.labelGraph_adj]
    exact ⟨fun h ↦ ⟨C ⟨s(x, y), h⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj : (↑(Finset.univ : Finset K) : Set K).PairwiseDisjoint
      fun i : K ↦ (C.labelGraph i).neighborFinset x := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro y hyi hyj
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.EdgeLabeling.labelGraph_adj] at hyi hyj
    exact hij (hyi.2.symm.trans hyj.2)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact congrArg Finset.card (by ext y; simp)

/-- The set of vertices incident to at least one edge of color `j` under `C`. -/
def colorIncidentVerts (C : G.EdgeLabeling K) (j : K) : Set V :=
  {v : V | ∃ w : V, (C.labelGraph j).Adj v w}

/-- Definitional unfolding of `colorIncidentVerts`. -/
theorem colorIncidentVerts_def (C : G.EdgeLabeling K) (j : K) :
    colorIncidentVerts C j = {v : V | ∃ w : V, (C.labelGraph j).Adj v w} := by rfl

/-- Membership characterization for `colorIncidentVerts`. -/
@[simp]
theorem mem_colorIncidentVerts_iff (C : G.EdgeLabeling K) (j : K) (v : V) :
    v ∈ colorIncidentVerts C j ↔ ∃ w : V, (C.labelGraph j).Adj v w := by rfl

/-- Every color appearing in `C` is incident to at least two vertices. -/
theorem two_le_encard_colorIncidentVerts_of_surjective {C : G.EdgeLabeling K}
    (hC : IsExactEdgeLabeling C) (j : K) : 2 ≤ (colorIncidentVerts C j).encard := by
  obtain ⟨⟨e, he⟩, hce⟩ := hC j
  induction e using Sym2.inductionOn with | hf u v =>
  have hadj : (C.labelGraph j).Adj u v :=
    (SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨he, hce⟩
  have hsub : ({u, v} : Set V) ⊆ colorIncidentVerts C j := by
    rintro x (rfl | rfl) <;> [exact ⟨v, hadj⟩; exact ⟨u, hadj.symm⟩]
  simpa [Set.encard_pair ((C.labelGraph j).ne_of_adj hadj)] using Set.encard_le_encard hsub

/-- Finite-cardinality version of `two_le_encard_colorIncidentVerts_of_surjective`. -/
theorem two_le_ncard_colorIncidentVerts_of_surjective [Finite V] {C : G.EdgeLabeling K}
    (hC : IsExactEdgeLabeling C) (j : K) : 2 ≤ (colorIncidentVerts C j).ncard := by
  have h := two_le_encard_colorIncidentVerts_of_surjective hC j
  rw [← (Set.toFinite (colorIncidentVerts C j)).cast_ncard_eq] at h
  exact_mod_cast h

/-- If merging colors along `f : K → K'` merges only colors with pairwise disjoint incident
vertex sets, any connected monochromatic copy of size `≥ 2` in `C.compRight f` is monochromatic
in `C`. -/
theorem hasMonochromaticCopy_of_merge_disjoint_parts {H : SimpleGraph W} [Nontrivial W]
    (hH : H.Connected) {C : G.EdgeLabeling K} {f : K → K'}
    (hdisj : ∀ ⦃i j : K⦄, f i = f j → i ≠ j →
      Disjoint (colorIncidentVerts C i) (colorIncidentVerts C j))
    (hm : HasMonochromaticCopy H (C.compRight f)) : HasMonochromaticCopy H C := by
  obtain ⟨_, ⟨g⟩⟩ := hm
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne W
  obtain ⟨w₀⟩ := hH.preconnected u₀ v₀
  cases w₀ with
  | nil => exact (huv₀ rfl).elim
  | @cons _ u₁ _ hadj₀ _ =>
    have hadj₀G : G.Adj (g u₀) (g u₁) :=
      (SimpleGraph.EdgeLabeling.labelGraph_le (C.compRight f)) (g.toHom.map_adj hadj₀)
    have hadj_share : ∀ {a' a b' : W} (ha' : H.Adj a' a) (hb : H.Adj a b')
        (ha'G : G.Adj (g a') (g a)) (hbG : G.Adj (g a) (g b')),
        C.get (g a') (g a) ha'G = C.get (g a) (g b') hbG := by
      intro a' a b' ha' hb ha'G hbG
      obtain ⟨_, hc₁⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj (g a') (g a)).mp
        (g.toHom.map_adj ha')
      obtain ⟨_, hc₂⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj (g a) (g b')).mp
        (g.toHom.map_adj hb)
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (hc₁.trans hc₂.symm) hne)
        ⟨g a', (SimpleGraph.EdgeLabeling.labelGraph_adj (g a) (g a')).mpr
          ⟨ha'G.symm, (C.get_comm (g a) (g a') ha'G).symm⟩⟩
        ⟨g b', (SimpleGraph.EdgeLabeling.labelGraph_adj (g a) (g b')).mpr ⟨hbG, rfl⟩⟩
    have hadj_walk : ∀ {a b b' a' : W} (p : H.Walk a b) (ha' : H.Adj a' a) (hb : H.Adj b b')
        (ha'G : G.Adj (g a') (g a)) (hbG : G.Adj (g b) (g b')),
        C.get (g a') (g a) ha'G = C.get (g b) (g b') hbG := by
      intro a b b' a' p
      induction p generalizing a' with
      | nil => intro ha' hb ha'G hbG; exact hadj_share ha' hb ha'G hbG
      | @cons _ _ _ hac _ ih =>
        intro ha' hb ha'G hbG
        have hacG := (SimpleGraph.EdgeLabeling.labelGraph_le (C.compRight f)) (g.toHom.map_adj hac)
        exact (hadj_share ha' hac ha'G hacG).trans (ih hac hb hacG hbG)
    refine ⟨C.get (g u₀) (g u₁) hadj₀G, ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, g.injective⟩⟩⟩
    have hxyG := (SimpleGraph.EdgeLabeling.labelGraph_le (C.compRight f)) (g.toHom.map_adj hxy)
    obtain ⟨p⟩ := hH.preconnected u₁ x
    exact (SimpleGraph.EdgeLabeling.labelGraph_adj (g x) (g y)).mpr
      ⟨hxyG, (hadj_walk p hadj₀ hxy hadj₀G hxyG).symm⟩

end ColoringPredicates

/-! ### 3. Graph Families, Ramsey Numbers, and Gallai–Ramsey Numbers -/

section FamiliesAndRamsey

/-- Universe-polymorphic vertex-connectivity invariance under graph isomorphism. -/
theorem iso_isVertexConnected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ∞} : G.IsVertexConnected k ↔ H.IsVertexConnected k := by
  have hcard : ENat.card V = ENat.card W := ENat.card_congr e.toEquiv
  rw [SimpleGraph.isVertexConnected_iff, SimpleGraph.isVertexConnected_iff, hcard]
  refine and_congr_right fun _ ↦ ⟨fun hG s hs ↦ ?_, fun hH s hs ↦ ?_⟩
  · let s' : Set V := e.symm '' s
    have hs' : s'.encard < k := by rwa [Function.Injective.encard_image e.symm.injective s]
    have hpc := hG hs'
    let g : G.induce s'ᶜ ≃g H.induce sᶜ :=
      { toFun := fun x ↦ ⟨e x.1, fun hx ↦ x.2 ⟨e x.1, hx, by simp⟩⟩
        invFun := fun y ↦
          ⟨e.symm y.1, fun ⟨z, hz, hzx⟩ ↦ y.2 (by simpa [e.symm.injective hzx] using hz)⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
        map_rel_iff' := e.map_rel_iff }
    intro x y; rw [← g.apply_symm_apply x, ← g.apply_symm_apply y]
    exact (hpc (g.symm x) (g.symm y)).map g.toHom
  · let s' : Set W := e '' s
    have hs' : s'.encard < k := by rwa [Function.Injective.encard_image e.injective s]
    have hpc := hH hs'
    let g : G.induce sᶜ ≃g H.induce s'ᶜ :=
      { toFun := fun x ↦ ⟨e x.1, fun ⟨z, hz, hzx⟩ ↦ x.2 (by simpa [e.injective hzx] using hz)⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun hx ↦ y.2 ⟨e.symm y.1, hx, by simp⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
        map_rel_iff' := e.map_rel_iff }
    intro x y; rw [← g.symm_apply_apply x, ← g.symm_apply_apply y]
    exact (hpc (g x) (g y)).map g.symm.toHom

/-- `C : G.EdgeLabeling K` contains a monochromatic copy from a family `ℋ` of finite graphs. -/
def HasMonochromaticFamilyCopy {V K : Type*} {G : SimpleGraph V}
    (ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop) (C : G.EdgeLabeling K) : Prop :=
  ∃ (i : K) (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H ∧ H ⊑ C.labelGraph i

/-- Definitional unfolding of `HasMonochromaticFamilyCopy`. -/
theorem hasMonochromaticFamilyCopy_def {V K : Type*} {G : SimpleGraph V}
    (ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop) (C : G.EdgeLabeling K) :
    HasMonochromaticFamilyCopy ℋ C =
      (∃ (i : K) (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H ∧ H ⊑ C.labelGraph i) := by rfl

/-- Characterization of `HasMonochromaticFamilyCopy`. -/
@[simp, grind =]
theorem hasMonochromaticFamilyCopy_iff {V K : Type*} {G : SimpleGraph V}
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} {C : G.EdgeLabeling K} :
    HasMonochromaticFamilyCopy ℋ C ↔
      ∃ (i : K) (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H ∧ H ⊑ C.labelGraph i := by rfl

/-- Upward monotonicity of `HasMonochromaticFamilyCopy` in the graph family. -/
theorem HasMonochromaticFamilyCopy.mono {V K : Type*} {G : SimpleGraph V}
    {ℋ₁ ℋ₂ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop}
    (hℋ : ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)), ℋ₁ H → ℋ₂ H) {C : G.EdgeLabeling K}
    (h : HasMonochromaticFamilyCopy ℋ₁ C) : HasMonochromaticFamilyCopy ℋ₂ C := by
  obtain ⟨i, m, H, hH, hsub⟩ := h; exact ⟨i, m, H, hℋ H hH, hsub⟩

/-- Pulling back a monochromatic family copy along `g : Copy G G'` yields one in `C`. -/
theorem HasMonochromaticFamilyCopy.pullback {V V' K : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} {C : G'.EdgeLabeling K}
    (g : SimpleGraph.Copy G G') (h : HasMonochromaticFamilyCopy ℋ (C.pullback g.toHom)) :
    HasMonochromaticFamilyCopy ℋ C := by
  obtain ⟨i, m, H, hH, hsub⟩ := h
  exact ⟨i, m, H, hH, hsub.trans (g.isContained_labelGraph_pullback C i)⟩

/-- Recoloring preserves monochromatic family copies. -/
theorem HasMonochromaticFamilyCopy.compRight {V K K' : Type*} {G : SimpleGraph V}
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} {C : G.EdgeLabeling K} (f : K → K')
    (h : HasMonochromaticFamilyCopy ℋ C) : HasMonochromaticFamilyCopy ℋ (C.compRight f) := by
  obtain ⟨i, m, H, hH, hsub⟩ := h
  obtain ⟨j, hj⟩ := HasMonochromaticCopy.compRight f ⟨i, hsub⟩
  exact ⟨j, m, H, hH, hj⟩

/-- The family $\mathcal{F}^\ell$ of finite $\ell$-vertex-connected simple graphs. -/
def vertexConnectedFamily (ℓ : ℕ) : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop :=
  fun _ H ↦ H.IsVertexConnected ℓ

/-- Definitional unfolding of `vertexConnectedFamily`. -/
theorem vertexConnectedFamily_def (ℓ : ℕ) :
    vertexConnectedFamily ℓ = fun (_ : ℕ) (H : SimpleGraph (Fin _)) ↦ H.IsVertexConnected ℓ := by
  rfl

/-- Characterization of `vertexConnectedFamily`. -/
@[simp, grind =]
theorem vertexConnectedFamily_iff {ℓ m : ℕ} {H : SimpleGraph (Fin m)} :
    vertexConnectedFamily ℓ H ↔ H.IsVertexConnected ℓ := by rfl

/-- The family $\mathcal{F}_n^\ell$ of $\ell$-vertex-connected simple graphs of order $n$. -/
def vertexConnectedOrderFamily (ℓ n : ℕ) : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop :=
  fun m H ↦ m = n ∧ H.IsVertexConnected ℓ

/-- Definitional unfolding of `vertexConnectedOrderFamily`. -/
theorem vertexConnectedOrderFamily_def (ℓ n : ℕ) :
    vertexConnectedOrderFamily ℓ n =
      fun (m : ℕ) (H : SimpleGraph (Fin m)) ↦ m = n ∧ H.IsVertexConnected ℓ := by rfl

/-- Characterization of `vertexConnectedOrderFamily`. -/
@[simp, grind =]
theorem vertexConnectedOrderFamily_iff {ℓ n m : ℕ} {H : SimpleGraph (Fin m)} :
    vertexConnectedOrderFamily ℓ n H ↔ m = n ∧ H.IsVertexConnected ℓ := by rfl

/-- On a finite vertex type, `HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C` holds iff
some color class contains an $\ell$-vertex-connected subgraph. -/
theorem hasMonochromaticFamilyCopy_vertexConnectedFamily_iff {V K : Type*} {G : SimpleGraph V}
    [Finite V] {C : G.EdgeLabeling K} {ℓ : ℕ} :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C ↔
      ∃ (i : K) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ := by
  constructor
  · rintro ⟨i, _, _, hH, ⟨f⟩⟩
    exact ⟨i, f.toSubgraph, (iso_isVertexConnected_iff f.isoToSubgraph).mp hH⟩
  · rintro ⟨i, H, hH⟩
    have : Finite H.verts := Subtype.finite
    let e : Fin (Nat.card H.verts) ≃ H.verts := (Finite.equivFin H.verts).symm
    let hiso : H.coe.comap e ≃g H.coe := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact ⟨i, Nat.card H.verts, H.coe.comap e, (iso_isVertexConnected_iff hiso).mpr hH,
      H.coe_isContained.trans' ⟨hiso.toCopy⟩⟩

/-- On a finite vertex type, `HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C` holds iff
some color class induces an $\ell$-vertex-connected subgraph on a subset `S : Finset V`. -/
theorem hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce {V K : Type*}
    {G : SimpleGraph V} [Finite V] {C : G.EdgeLabeling K} {ℓ : ℕ} :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C ↔
      ∃ (i : K) (S : Finset V), ((C.labelGraph i).induce (S : Set V)).IsVertexConnected ℓ := by
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff]
  constructor
  · rintro ⟨i, H, hH⟩
    have : Fintype H.verts := Fintype.ofFinite H.verts
    let hiso : (C.labelGraph i).induce (H.verts.toFinset : Set V) ≃g
        (C.labelGraph i).induce H.verts :=
      { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨i, H.verts.toFinset,
      (iso_isVertexConnected_iff hiso).mpr (hH.mono fun _ _ hxy ↦ H.adj_sub hxy)⟩
  · rintro ⟨i, S, hS⟩
    let f := SimpleGraph.Copy.induce (C.labelGraph i) (S : Set V)
    exact ⟨i, f.toSubgraph, (iso_isVertexConnected_iff f.isoToSubgraph).mp hS⟩

/-- Disjoint-part recoloring lemma for `vertexConnectedFamily ℓ` when `1 ≤ ℓ`. -/
theorem hasMonochromaticFamilyCopy_vertexConnectedFamily_of_merge_disjoint_parts
    {V K K' : Type*} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {C : G.EdgeLabeling K}
    {f : K → K'}
    (hdisj : ∀ ⦃i j : K⦄, f i = f j → i ≠ j →
      Disjoint (colorIncidentVerts C i) (colorIncidentVerts C j))
    (hm : HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) (C.compRight f)) :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  obtain ⟨c', m, H, hH, hsub⟩ := hm
  rw [vertexConnectedFamily_iff] at hH
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by
    have h1 := hH.add_one_le_natCard; rw [Nat.card_fin] at h1; omega)
  have hconn : H.Connected := (hH.anti (by exact_mod_cast hℓ)).connected one_ne_zero
  obtain ⟨i, hi⟩ := hasMonochromaticCopy_of_merge_disjoint_parts hconn hdisj ⟨c', hsub⟩
  exact ⟨i, m, H, hH, hi⟩

/-- On a finite vertex type, `HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C`
holds iff some color class induces an $\ell$-vertex-connected subgraph on a subset of size `n`. -/
theorem hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_iff_induce {V K : Type*}
    {G : SimpleGraph V} {C : G.EdgeLabeling K} {ℓ n : ℕ} :
    HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C ↔
      ∃ (i : K) (S : Finset V),
        S.card = n ∧ ((C.labelGraph i).induce (S : Set V)).IsVertexConnected ℓ := by
  constructor
  · rintro ⟨i, m, H, ⟨rfl, hH⟩, ⟨f⟩⟩
    classical
    let hiso : (C.labelGraph i).induce (Finset.univ.image f.toHom : Set V) ≃g
        (C.labelGraph i).induce f.toSubgraph.verts :=
      { toFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
        invFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨i, Finset.univ.image f.toHom, ?_, ?_⟩
    · rw [Finset.card_image_of_injective Finset.univ f.injective, Finset.card_fin]
    · exact (iso_isVertexConnected_iff hiso).mpr
        (((iso_isVertexConnected_iff f.isoToSubgraph).mp hH).mono
          fun _ _ h ↦ f.toSubgraph.adj_sub h)
  · rintro ⟨i, S, hS, hconn⟩
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
    let hiso : ((C.labelGraph i).induce (S : Set V)).comap e ≃g
        (C.labelGraph i).induce (S : Set V) := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact ⟨i, n, _, ⟨rfl, (iso_isVertexConnected_iff hiso).mpr hconn⟩,
      (SimpleGraph.Copy.induce (C.labelGraph i) (S : Set V)).isContained.trans' ⟨hiso.toCopy⟩⟩

/-- The family Ramsey number $\mathrm{R}_k(\mathcal{H})$. -/
noncomputable def familyRamseyNumber (k : ℕ)
    (ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), HasMonochromaticFamilyCopy ℋ C}

/-- Definitional unfolding of `familyRamseyNumber`. -/
theorem familyRamseyNumber_def (k : ℕ) (ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop) :
    familyRamseyNumber k ℋ = sInf {n : ℕ | 1 ≤ n ∧
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), HasMonochromaticFamilyCopy ℋ C} := by rfl

/-- `familyRamseyNumber k ℋ` is the least element of its defining set. -/
theorem isLeast_familyRamseyNumber {k : ℕ} {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop}
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H) :
    IsLeast {n : ℕ | 1 ≤ n ∧
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), HasMonochromaticFamilyCopy ℋ C}
      (familyRamseyNumber k ℋ) := by
  have hne : {n : ℕ | 1 ≤ n ∧
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        HasMonochromaticFamilyCopy ℋ C}.Nonempty := by
    obtain ⟨m, H, hmH⟩ := hℋ
    obtain ⟨N, hN⟩ := SimpleGraph.exists_top_isEdgeRamsey (κ := Fin k) (fun _ ↦ H)
    refine ⟨max 1 N, le_max_left 1 N, fun C ↦ ?_⟩
    have hmono := (SimpleGraph.isContained_top_iff.mpr
      ⟨Fin.castLEEmb (le_max_right 1 N)⟩).isEdgeRamsey hN
    obtain ⟨i, hi⟩ := SimpleGraph.isEdgeRamsey_iff.mp hmono C
    exact ⟨i, m, H, hmH, hi⟩
  exact ⟨Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- `1 ≤ familyRamseyNumber k ℋ` whenever `ℋ` is nonempty. -/
theorem one_le_familyRamseyNumber {k : ℕ} {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop}
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H) :
    1 ≤ familyRamseyNumber k ℋ :=
  (isLeast_familyRamseyNumber hℋ).1.1

/-- Threshold characterization for `familyRamseyNumber`. -/
theorem familyRamseyNumber_le_iff {k N : ℕ} {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop}
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H) :
    familyRamseyNumber k ℋ ≤ N ↔
      1 ≤ N ∧
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin k), HasMonochromaticFamilyCopy ℋ C := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ Nat.sInf_le hmem⟩
  have hmem := (isLeast_familyRamseyNumber (k := k) hℋ).1
  refine ⟨hmem.1.trans hle, fun C ↦ ?_⟩
  let g : SimpleGraph.Copy (⊤ : SimpleGraph (Fin (familyRamseyNumber k ℋ)))
      (⊤ : SimpleGraph (Fin N)) :=
    (SimpleGraph.isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).some
  exact (hmem.2 (SimpleGraph.EdgeLabeling.pullback C g.toHom)).pullback g

/-- Lower-bound witness criterion for `familyRamseyNumber`. -/
theorem le_familyRamseyNumber_of_exists_avoiding {k N : ℕ}
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop}
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H)
    (havoid : ∃ C : SimpleGraph.TopEdgeLabeling (Fin (N - 1)) (Fin k),
      ¬ HasMonochromaticFamilyCopy ℋ C) : N ≤ familyRamseyNumber k ℋ := by
  by_contra! hlt
  obtain ⟨C, hC⟩ := havoid
  exact hC (((familyRamseyNumber_le_iff hℋ).mp (Nat.le_pred_of_lt hlt)).2 C)

/-- Family Ramsey numbers are antitone in the graph family. -/
theorem familyRamseyNumber_mono {k : ℕ} {ℋ₁ ℋ₂ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop}
    (hℋ₁ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ₁ H)
    (hsub : ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)), ℋ₁ H → ℋ₂ H) :
    familyRamseyNumber k ℋ₂ ≤ familyRamseyNumber k ℋ₁ :=
  Nat.sInf_le ⟨(isLeast_familyRamseyNumber hℋ₁).1.1,
    fun C ↦ ((isLeast_familyRamseyNumber hℋ₁).1.2 C).mono hsub⟩

/-- The Gallai–Ramsey number $\mathrm{gr}_k(G : \mathcal{H})$. -/
noncomputable def gallaiRamseyNumber {W : Type*} (k : ℕ) (G : SimpleGraph W)
    (ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧
    (∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), IsExactEdgeLabeling C) ∧
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      IsExactEdgeLabeling C → HasRainbowCopy G C ∨ HasMonochromaticFamilyCopy ℋ C}

/-- Definitional unfolding of `gallaiRamseyNumber`. -/
theorem gallaiRamseyNumber_def {W : Type*} (k : ℕ) (G : SimpleGraph W)
    (ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop) :
    gallaiRamseyNumber k G ℋ = sInf {n : ℕ | 1 ≤ n ∧
      (∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), IsExactEdgeLabeling C) ∧
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        IsExactEdgeLabeling C → HasRainbowCopy G C ∨ HasMonochromaticFamilyCopy ℋ C} := by rfl

/-- The connectivity Ramsey number $\mathrm{R}_k(\mathcal{F}^\ell)$. -/
noncomputable def connectivityRamseyNumber (k ℓ : ℕ) : ℕ :=
  familyRamseyNumber k (vertexConnectedFamily ℓ)

/-- Definitional unfolding of `connectivityRamseyNumber`. -/
theorem connectivityRamseyNumber_def (k ℓ : ℕ) :
    connectivityRamseyNumber k ℓ = familyRamseyNumber k (vertexConnectedFamily ℓ) := by rfl

/-- The Gallai–Ramsey connectivity number $\mathrm{gr}_k(G : \mathcal{F}^\ell)$. -/
noncomputable def gallaiRamseyConnectivity {W : Type*} (k : ℕ) (G : SimpleGraph W)
    (ℓ : ℕ) : ℕ :=
  gallaiRamseyNumber k G (vertexConnectedFamily ℓ)

/-- Definitional unfolding of `gallaiRamseyConnectivity`. -/
theorem gallaiRamseyConnectivity_def {W : Type*} (k : ℕ) (G : SimpleGraph W) (ℓ : ℕ) :
    gallaiRamseyConnectivity k G ℓ = gallaiRamseyNumber k G (vertexConnectedFamily ℓ) := by rfl

/-- The fixed-order Gallai–Ramsey connectivity number $\mathrm{gr}_k(G : \mathcal{F}_n^\ell)$. -/
noncomputable def gallaiRamseyConnectivityOrder {W : Type*} (k : ℕ) (G : SimpleGraph W)
    (ℓ n : ℕ) : ℕ :=
  gallaiRamseyNumber k G (vertexConnectedOrderFamily ℓ n)

/-- Definitional unfolding of `gallaiRamseyConnectivityOrder`. -/
theorem gallaiRamseyConnectivityOrder_def {W : Type*} (k : ℕ) (G : SimpleGraph W) (ℓ n : ℕ) :
    gallaiRamseyConnectivityOrder k G ℓ n =
      gallaiRamseyNumber k G (vertexConnectedOrderFamily ℓ n) := by rfl

/-- The basic lower bound $\lceil (1 + \sqrt{1 + 8k}) / 2 \rceil$ for exact $k$-colorings. -/
noncomputable def basicLowerBound (k : ℕ) : ℕ :=
  ⌈(1 + Real.sqrt (1 + 8 * (k : ℝ))) / 2⌉₊

/-- Definitional unfolding of `basicLowerBound`. -/
theorem basicLowerBound_def (k : ℕ) :
    basicLowerBound k = ⌈(1 + Real.sqrt (1 + 8 * (k : ℝ))) / 2⌉₊ := by rfl

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩

/-- Exact threshold characterization of `basicLowerBound k`. -/
theorem basicLowerBound_le_iff {k n : ℕ} :
    basicLowerBound k ≤ n ↔ 1 ≤ n ∧ k ≤ n.choose 2 := by
  rw [basicLowerBound_def, Nat.ceil_le]
  cases n with
  | zero =>
    refine ⟨fun h ↦ ?_, fun ⟨h1, _⟩ ↦ absurd h1 (by decide)⟩
    have hsqrt : (0 : ℝ) ≤ Real.sqrt (1 + 8 * (k : ℝ)) := Real.sqrt_nonneg _
    simp only [Nat.cast_zero] at h; linarith
  | succ m =>
    simp only [Nat.succ_le_succ (Nat.zero_le m), true_and]
    have hm0 : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hdiv : (1 + Real.sqrt (1 + 8 * (k : ℝ))) / 2 ≤ ((m + 1 : ℕ) : ℝ) ↔
        Real.sqrt (1 + 8 * (k : ℝ)) ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
      constructor <;> intro h <;> linarith
    rw [hdiv, Real.sqrt_le_left hm0]
    have hsq : 1 + 8 * (k : ℝ) ≤ (2 * ((m + 1 : ℕ) : ℝ) - 1) ^ 2 ↔
        (2 * k : ℝ) ≤ ((m + 1) * m : ℕ) := by push_cast; constructor <;> intro h <;> nlinarith
    rw [hsq]
    have hnat : 2 * k ≤ (m + 1) * m ↔ k ≤ (m + 1).choose 2 := by
      have hch := two_mul_choose_two (m + 1); simp only [Nat.add_sub_cancel] at hch; omega
    rw [← hnat]; exact_mod_cast Iff.rfl

/-- For `1 ≤ k`, `2 ≤ basicLowerBound k`. -/
theorem two_le_basicLowerBound {k : ℕ} (hk : 1 ≤ k) : 2 ≤ basicLowerBound k := by
  by_contra! hlt
  have h := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
  norm_num at h; omega

/-- For `1 ≤ k`, an exact `k`-edge-coloring of `K_n` exists iff `basicLowerBound k ≤ n`. -/
theorem exists_isExactEdgeLabeling_fin_iff {n k : ℕ} (hk : 1 ≤ k) :
    (∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), IsExactEdgeLabeling C) ↔
      basicLowerBound k ≤ n := by
  rw [exists_isExactEdgeLabeling_top_iff (by simpa using hk), Fintype.card_fin, Fintype.card_fin,
    basicLowerBound_le_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  by_contra! hn; have : n = 0 := by omega
  subst this; simp at h; omega

/-- `gallaiRamseyNumber k G ℋ` is the least element of its defining set. -/
theorem isLeast_gallaiRamseyNumber {W : Type*} {k : ℕ} (G : SimpleGraph W)
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hk : 1 ≤ k)
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H) :
    IsLeast {n : ℕ | 1 ≤ n ∧
      (∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), IsExactEdgeLabeling C) ∧
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        IsExactEdgeLabeling C → HasRainbowCopy G C ∨ HasMonochromaticFamilyCopy ℋ C}
      (gallaiRamseyNumber k G ℋ) := by
  have hne : {n : ℕ | 1 ≤ n ∧
      (∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), IsExactEdgeLabeling C) ∧
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        IsExactEdgeLabeling C → HasRainbowCopy G C ∨ HasMonochromaticFamilyCopy ℋ C}.Nonempty := by
    let N := max (basicLowerBound k) (familyRamseyNumber k ℋ)
    refine ⟨N, le_trans (le_trans (by omega) (two_le_basicLowerBound hk)) (le_max_left _ _),
      (exists_isExactEdgeLabeling_fin_iff hk).mpr (le_max_left _ _), fun C _ ↦ ?_⟩
    exact Or.inr (((familyRamseyNumber_le_iff hℋ).mp (le_max_right _ _)).2 C)
  exact ⟨Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- Membership of `gallaiRamseyNumber k G ℋ` in its defining set. -/
theorem gallaiRamseyNumber_mem {W : Type*} {k : ℕ} (G : SimpleGraph W)
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hk : 1 ≤ k)
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H) :
    1 ≤ gallaiRamseyNumber k G ℋ ∧
    (∃ C : SimpleGraph.TopEdgeLabeling (Fin (gallaiRamseyNumber k G ℋ)) (Fin k),
      IsExactEdgeLabeling C) ∧
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin (gallaiRamseyNumber k G ℋ)) (Fin k),
      IsExactEdgeLabeling C → HasRainbowCopy G C ∨ HasMonochromaticFamilyCopy ℋ C :=
  (isLeast_gallaiRamseyNumber G hk hℋ).1

/-- Upper bound for `gallaiRamseyNumber` from a witnessing vertex count `N`. -/
theorem gallaiRamseyNumber_le_of_mem {W : Type*} {k N : ℕ} (G : SimpleGraph W)
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hN : 1 ≤ N)
    (hex : ∃ C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin k), IsExactEdgeLabeling C)
    (hfor : ∀ C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin k),
      IsExactEdgeLabeling C → HasRainbowCopy G C ∨ HasMonochromaticFamilyCopy ℋ C) :
    gallaiRamseyNumber k G ℋ ≤ N := Nat.sInf_le ⟨hN, hex, hfor⟩

/-- Lower-bound characterization for `gallaiRamseyNumber`. -/
theorem le_gallaiRamseyNumber_iff {W : Type*} {k N : ℕ} (G : SimpleGraph W)
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hk : 1 ≤ k)
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H) :
    N ≤ gallaiRamseyNumber k G ℋ ↔
      ∀ n, 1 ≤ n → basicLowerBound k ≤ n → n < N →
        ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C ∧ ¬ HasRainbowCopy G C ∧ ¬ HasMonochromaticFamilyCopy ℋ C := by
  refine ⟨fun hle n hn1 hnb hlt ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hfor
    have hmem : gallaiRamseyNumber k G ℋ ≤ n :=
      gallaiRamseyNumber_le_of_mem G hn1 ((exists_isExactEdgeLabeling_fin_iff hk).mpr hnb)
        fun C hC ↦ by by_contra! hnot; exact absurd (hfor C hC hnot.1) hnot.2
    omega
  · by_contra! hlt
    have hmem := gallaiRamseyNumber_mem G hk hℋ
    obtain ⟨C, hCex, hCr, hCm⟩ := h (gallaiRamseyNumber k G ℋ) hmem.1
      ((exists_isExactEdgeLabeling_fin_iff hk).mp hmem.2.1) hlt
    exact (hmem.2.2 C hCex).elim hCr hCm

/-- Gallai–Ramsey numbers are antitone in the graph family. -/
theorem gallaiRamseyNumber_mono {W : Type*} {k : ℕ} (G : SimpleGraph W)
    {ℋ₁ ℋ₂ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hk : 1 ≤ k)
    (hℋ₁ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ₁ H)
    (hsub : ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)), ℋ₁ H → ℋ₂ H) :
    gallaiRamseyNumber k G ℋ₂ ≤ gallaiRamseyNumber k G ℋ₁ :=
  gallaiRamseyNumber_le_of_mem G (gallaiRamseyNumber_mem G hk hℋ₁).1
    (gallaiRamseyNumber_mem G hk hℋ₁).2.1 fun C hC ↦
      ((gallaiRamseyNumber_mem G hk hℋ₁).2.2 C hC).elim Or.inl fun hm ↦ Or.inr (hm.mono hsub)

/-- Monotonicity comparison between $\mathrm{gr}_k(G : \mathcal{F}^\ell)$ and
$\mathrm{gr}_k(G : \mathcal{F}_n^\ell)$ for `ℓ + 1 ≤ n` and `1 ≤ k`. -/
theorem gallaiRamseyConnectivity_le_gallaiRamseyConnectivityOrder {W : Type*} {k ℓ n : ℕ}
    (G : SimpleGraph W) (hk : 1 ≤ k) (hn : ℓ + 1 ≤ n) :
    gallaiRamseyConnectivity k G ℓ ≤ gallaiRamseyConnectivityOrder k G ℓ n :=
  gallaiRamseyNumber_mono G hk ⟨n, ⊤, rfl, by
    rw [SimpleGraph.isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hn⟩ fun _ _ h ↦ h.2

/-- Inequality `(\ref{basiclower})`: `basicLowerBound k ≤ gallaiRamseyNumber k G ℋ`. -/
theorem basicLowerBound_le_gallaiRamseyNumber {W : Type*} {k : ℕ} (G : SimpleGraph W)
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hk : 1 ≤ k)
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H) :
    basicLowerBound k ≤ gallaiRamseyNumber k G ℋ :=
  (exists_isExactEdgeLabeling_fin_iff hk).mp (gallaiRamseyNumber_mem G hk hℋ).2.1

/-- If every graph in `ℋ` has at least `2` edges, `k ≤ (familyRamseyNumber k ℋ).choose 2`. -/
theorem le_choose_two_familyRamseyNumber {k : ℕ}
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop}
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H)
    (hedge : ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)), ℋ H → 2 ≤ H.edgeSet.ncard) :
    k ≤ (familyRamseyNumber k ℋ).choose 2 := by
  classical
  by_contra! hlt
  let N := familyRamseyNumber k ℋ
  have he : Fintype.card (⊤ : SimpleGraph (Fin N)).edgeSet ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact hlt.le
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le he
  let C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin k) := fun e ↦ ι e
  obtain ⟨i, m, H, hH, ⟨f⟩⟩ := (isLeast_familyRamseyNumber hℋ).1.2 C
  have hsub : Subsingleton (C.labelGraph i).edgeSet :=
    ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext (by
      induction e₁ using Sym2.inductionOn with | hf u₁ v₁ =>
      induction e₂ using Sym2.inductionOn with | hf u₂ v₂ =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at he₁ he₂
      have h1 : C ⟨s(u₁, v₁), he₁.1⟩ = i := he₁.2
      have h2 : C ⟨s(u₂, v₂), he₂.1⟩ = i := he₂.2
      exact congrArg (fun x : (⊤ : SimpleGraph (Fin N)).edgeSet ↦ x.1)
        (ι.injective (h1.trans h2.symm)))⟩
  have hle1 : (C.labelGraph i).edgeFinset.card ≤ 1 := by
    rw [SimpleGraph.edgeFinset_card]
    exact @Fintype.card_le_one_iff_subsingleton _ _ |>.mpr hsub
  have hle : H.edgeFinset.card ≤ (C.labelGraph i).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_le_of_injective _ f.mapEdgeSet.injective
  have h2 : 2 ≤ H.edgeFinset.card := by
    simpa only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hedge H hH
  omega

/-- `gallaiRamseyNumber k G ℋ ≤ familyRamseyNumber k ℋ` when every member of `ℋ` has at least
`2` edges. -/
theorem gallaiRamseyNumber_le_familyRamseyNumber {W : Type*} {k : ℕ} (G : SimpleGraph W)
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hk : 1 ≤ k)
    (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H)
    (hedge : ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)), ℋ H → 2 ≤ H.edgeSet.ncard) :
    gallaiRamseyNumber k G ℋ ≤ familyRamseyNumber k ℋ := by
  have hmem := (isLeast_familyRamseyNumber (k := k) hℋ).1
  refine gallaiRamseyNumber_le_of_mem G hmem.1 ?_ fun C _ ↦ Or.inr (hmem.2 C)
  exact (exists_isExactEdgeLabeling_top_iff (by simpa using hk)).mpr
    (by simpa using le_choose_two_familyRamseyNumber hℋ hedge)

private theorem exists_exact_extension_top_coloring {n k : ℕ} (hkn : k ≤ n.choose 2)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) :
    ∃ C' : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), IsExactEdgeLabeling C' ∧
      ∀ j : Fin k, C'.labelGraph j ≤ C.labelGraph j ∨ (C'.labelGraph j).edgeSet.Subsingleton := by
  classical
  let E := (⊤ : SimpleGraph (Fin n)).edgeSet
  let used : Finset (Fin k) := Finset.univ.image C
  have hrep : ∀ i ∈ used, ∃ e : E, C e = i := fun i hi ↦
    let ⟨e, _, he⟩ := Finset.mem_image.mp hi; ⟨e, he⟩
  let rep : used → E := fun i ↦ (hrep i.1 i.2).choose
  let kept : Finset E := Finset.univ.image rep
  let unused : Finset (Fin k) := Finset.univ \ used
  let avail : Finset E := Finset.univ \ kept
  have hle_avail : unused.card ≤ avail.card := by
    have hE : (Finset.univ : Finset E).card = n.choose 2 := by
      rw [Finset.card_univ, ← SimpleGraph.edgeFinset_card,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have h1 : unused.card = k - used.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h2 : avail.card = n.choose 2 - kept.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, hE]
    have hkc : kept.card ≤ used.card := Finset.card_image_le.trans (by simp)
    omega
  have hcard_le : Fintype.card unused ≤ Fintype.card avail := by
    simpa only [Fintype.card_coe] using hle_avail
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let C' : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k) := fun e ↦
    if he : e ∈ Set.range (Subtype.val ∘ ι) then ((Set.mem_range.mp he).choose : unused).1 else C e
  refine ⟨C', fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hju : j ∈ used
    · refine ⟨rep ⟨j, hju⟩, ?_⟩
      have hnot : rep ⟨j, hju⟩ ∉ Set.range (Subtype.val ∘ ι) := by
        rintro ⟨u, hu⟩
        have h1 : (ι u).1 ∈ kept := by
          change (Subtype.val ∘ ι) u ∈ kept
          rw [hu]; exact Finset.mem_image_of_mem rep (Finset.mem_univ (⟨j, hju⟩ : used))
        exact (Finset.mem_sdiff.mp (ι u).2).2 h1
      simp only [C', hnot, dite_false]; exact (hrep j hju).choose_spec
    · have hj : j ∈ unused := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hju⟩
      refine ⟨(ι ⟨j, hj⟩).1, ?_⟩
      have hmem : (ι ⟨j, hj⟩).1 ∈ Set.range (Subtype.val ∘ ι) := ⟨⟨j, hj⟩, rfl⟩
      simp only [C', hmem, dite_true]
      exact congrArg Subtype.val ((Subtype.val_injective.comp ι.injective)
        (Set.mem_range.mp hmem).choose_spec)
  · by_cases hju : j ∈ used
    · left; intro x y hxy
      rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hxy ⊢
      refine ⟨hxy.1, ?_⟩
      by_cases he : (⟨s(x, y), hxy.1⟩ : E) ∈ Set.range (Subtype.val ∘ ι)
      · exfalso
        have hc : C' ⟨s(x, y), hxy.1⟩ = j := hxy.2
        simp only [C', he, dite_true] at hc
        exact (Finset.mem_sdiff.mp (Set.mem_range.mp he).choose.2).2 (hc ▸ hju)
      · have hc : C' ⟨s(x, y), hxy.1⟩ = j := hxy.2
        simp only [C', he, dite_false] at hc
        exact hc
    · right; intro e₁ he₁ e₂ he₂
      induction e₁ using Sym2.inductionOn with | hf x₁ y₁ =>
      induction e₂ using Sym2.inductionOn with | hf x₂ y₂ =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at he₁ he₂
      have hm (x y : Fin n) (h1 : x ≠ y) (hc : C.get x y h1 = j → False) :
          C' ⟨s(x, y), h1⟩ = j → (⟨s(x, y), h1⟩ : E) ∈ Set.range (Subtype.val ∘ ι) := by
        intro hc'
        by_contra hnot; simp only [C', hnot, dite_false] at hc'; exact hc hc'
      have hnu (x y : Fin n) (h1 : x ≠ y) : C.get x y h1 ≠ j := fun h ↦
        hju (Finset.mem_image.mpr ⟨⟨s(x, y), h1⟩, Finset.mem_univ _, h⟩)
      have hm1 := hm x₁ y₁ he₁.1 (hnu x₁ y₁ he₁.1) he₁.2
      have hm2 := hm x₂ y₂ he₂.1 (hnu x₂ y₂ he₂.1) he₂.2
      have hc1 : C' ⟨s(x₁, y₁), he₁.1⟩ = j := he₁.2
      have hc2 : C' ⟨s(x₂, y₂), he₂.1⟩ = j := he₂.2
      simp only [C', hm1, hm2, dite_true] at hc1 hc2
      have h1 := congrArg (fun x : E ↦ x.1) (Set.mem_range.mp hm1).choose_spec
      have h2 := congrArg (fun x : E ↦ x.1) (Set.mem_range.mp hm2).choose_spec
      have hcho : (Set.mem_range.mp hm1).choose = (Set.mem_range.mp hm2).choose :=
        Subtype.ext (hc1.trans hc2.symm)
      exact h1.symm.trans (by rw [hcho]; exact h2)

/-- When `k < |E(G)|` and every member of `ℋ` has at least `2` edges,
`gallaiRamseyNumber k G ℋ = familyRamseyNumber k ℋ`. -/
theorem gallaiRamseyNumber_eq_familyRamseyNumber_of_lt_card_edgeFinset {W : Type*}
    {k : ℕ} (G : SimpleGraph W) [Fintype G.edgeSet]
    {ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop} (hk : 1 ≤ k)
    (hG : k < G.edgeFinset.card) (hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H)
    (hedge : ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)), ℋ H → 2 ≤ H.edgeSet.ncard) :
    gallaiRamseyNumber k G ℋ = familyRamseyNumber k ℋ := by
  classical
  apply le_antisymm (gallaiRamseyNumber_le_familyRamseyNumber G hk hℋ hedge)
  have hmem := gallaiRamseyNumber_mem G hk hℋ
  have hkn : k ≤ (gallaiRamseyNumber k G ℋ).choose 2 := by
    simpa using (exists_isExactEdgeLabeling_top_iff (V := Fin (gallaiRamseyNumber k G ℋ))
      (K := Fin k) (by simpa using hk)).mp hmem.2.1
  refine Nat.sInf_le ⟨hmem.1, fun C ↦ ?_⟩
  obtain ⟨C', hC'ex, hC'sub⟩ := exists_exact_extension_top_coloring hkn C
  rcases hmem.2.2 C' hC'ex with hrain | ⟨i, m, H, hH, ⟨f⟩⟩
  · exact (not_hasRainbowCopy_of_card_lt_card_edgeFinset (by simpa using hG) hrain).elim
  · rcases hC'sub i with hle | hsub
    · exact ⟨i, m, H, hH, SimpleGraph.IsContained.mono_right ⟨f⟩ hle⟩
    · exfalso
      have hle : H.edgeFinset.card ≤ (C'.labelGraph i).edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
        exact Fintype.card_le_of_injective _ f.mapEdgeSet.injective
      have h1 : (C'.labelGraph i).edgeFinset.card ≤ 1 := by
        rw [SimpleGraph.edgeFinset_card, Fintype.card_le_one_iff_subsingleton]
        exact ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
      have h2 : 2 ≤ H.edgeFinset.card := by
        simpa only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hedge H hH
      omega

/-- Counterexample showing that the hypothesis `2 ≤ |E(H)|` in
`gallaiRamseyNumber_le_familyRamseyNumber` and
`gallaiRamseyNumber_eq_familyRamseyNumber_of_lt_card_edgeFinset` cannot be dropped:
for `G = P_5` (`|E(G)| = 4`), `k = 3 < 4`, and `ℋ = {K_2}` (where `K_2` is nonempty with `1` edge),
`familyRamseyNumber 3 ℋ = 2` whereas `gallaiRamseyNumber 3 (SimpleGraph.pathGraph 5) ℋ = 3`. -/
theorem gallaiRamseyNumber_gt_familyRamseyNumber_singleton_completeGraph_two :
    let ℋ : ∀ ⦃m : ℕ⦄, SimpleGraph (Fin m) → Prop := fun m H ↦ m = 2 ∧ H = ⊤
    (3 : ℕ) < (SimpleGraph.pathGraph 5).edgeFinset.card ∧
      familyRamseyNumber 3 ℋ = 2 ∧
      gallaiRamseyNumber 3 (SimpleGraph.pathGraph 5) ℋ = 3 := by
  intro ℋ
  have hℋ : ∃ (m : ℕ) (H : SimpleGraph (Fin m)), ℋ H := ⟨2, ⊤, rfl, rfl⟩
  have hRle : familyRamseyNumber 3 ℋ ≤ 2 := by
    refine Nat.sInf_le ⟨by decide, fun C ↦ ?_⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine ⟨C.get 0 1 h01, 2, ⊤, ⟨rfl, rfl⟩, ⟨⟨⟨id, fun {x y} hxy ↦ ?_⟩, Function.injective_id⟩⟩⟩
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    refine ⟨hxy, ?_⟩
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · rfl
    · exact C.get_comm 0 1 (by decide)
    · exact absurd rfl hxy
  have hRge : 2 ≤ familyRamseyNumber 3 ℋ := by
    refine le_familyRamseyNumber_of_exists_avoiding hℋ ⟨fun ⟨_, _⟩ ↦ 0, ?_⟩
    rintro ⟨_, m, _, ⟨rfl, _⟩, ⟨f⟩⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle
  have hR : familyRamseyNumber 3 ℋ = 2 := le_antisymm hRle hRge
  have hgr_ge : 3 ≤ gallaiRamseyNumber 3 (SimpleGraph.pathGraph 5) ℋ := by
    have hb := basicLowerBound_le_gallaiRamseyNumber (SimpleGraph.pathGraph 5) (k := 3)
      (by decide) hℋ
    have hb3 : 3 ≤ basicLowerBound 3 := by
      by_contra! hlt
      have hle2 : basicLowerBound 3 ≤ 2 := by omega
      have hch := (basicLowerBound_le_iff.mp hle2).2
      norm_num at hch
    omega
  have hgr_le : gallaiRamseyNumber 3 (SimpleGraph.pathGraph 5) ℋ ≤ 3 := by
    refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by decide) ?_ fun C _ ↦ ?_
    · exact (exists_isExactEdgeLabeling_top_iff (by decide)).mpr (by decide)
    · right
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      refine ⟨C.get 0 1 h01, 2, ⊤, ⟨rfl, rfl⟩, ⟨⟨⟨Fin.castLE (by decide), fun {x y} hxy ↦ ?_⟩,
        (Fin.castLEEmb (by decide)).injective⟩⟩⟩
      rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
      have hne : Fin.castLE (by decide) x ≠ (Fin.castLE (by decide) y : Fin 3) :=
        (Fin.castLEEmb (by decide)).injective.ne hxy
      refine ⟨hne, ?_⟩
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · rfl
      · exact C.get_comm 0 1 (by decide)
      · exact absurd rfl hxy
  exact ⟨by rw [card_edgeFinset_pathGraph_five]; decide, hR, le_antisymm hgr_le hgr_ge⟩

end FamiliesAndRamsey

/-! ### 4. Structural Coloring Templates: Dominant Color and `G_1(n)` -/

section ColoringTemplates

variable {V K K' : Type*}

/-- Color `d : K` is dominant in `C : TopEdgeLabeling V K` if the incident vertex sets
`colorIncidentVerts C j` for all `j ≠ d` are pairwise disjoint. -/
def IsDominantColor (C : SimpleGraph.TopEdgeLabeling V K) (d : K) : Prop :=
  ∀ ⦃j₁ j₂ : K⦄, j₁ ≠ d → j₂ ≠ d → j₁ ≠ j₂ →
    Disjoint (colorIncidentVerts C j₁) (colorIncidentVerts C j₂)

/-- Definitional unfolding of `IsDominantColor`. -/
theorem isDominantColor_def (C : SimpleGraph.TopEdgeLabeling V K) (d : K) :
    IsDominantColor C d = (∀ ⦃j₁ j₂ : K⦄, j₁ ≠ d → j₂ ≠ d → j₁ ≠ j₂ →
      Disjoint (colorIncidentVerts C j₁) (colorIncidentVerts C j₂)) := by rfl

/-- Characterization of `IsDominantColor` as no vertex meeting two distinct non-`d` colors. -/
theorem isDominantColor_iff (C : SimpleGraph.TopEdgeLabeling V K) (d : K) :
    IsDominantColor C d ↔
      ∀ (v x y : V) (hvx : v ≠ x) (hvy : v ≠ y),
        C.get v x hvx ≠ d → C.get v y hvy ≠ d → C.get v x hvx = C.get v y hvy := by
  refine ⟨fun h v x y hvx hvy hx hy ↦ ?_, fun h j₁ j₂ hj₁ hj₂ hne ↦ ?_⟩
  · by_contra hne
    exact Set.disjoint_left.mp (h hx hy hne)
      ⟨x, (SimpleGraph.TopEdgeLabeling.labelGraph_adj v x).mpr ⟨hvx, rfl⟩⟩
      ⟨y, (SimpleGraph.TopEdgeLabeling.labelGraph_adj v y).mpr ⟨hvy, rfl⟩⟩
  · rw [Set.disjoint_left]; rintro v ⟨x, hvx⟩ ⟨y, hvy⟩
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hvx hvy
    obtain ⟨hvx', rfl⟩ := hvx; obtain ⟨hvy', rfl⟩ := hvy
    exact hne (h v x y hvx' hvy' hj₁ hj₂)

/-- Partition form of dominance for color `d`. -/
def IsDominantColorPartition (C : SimpleGraph.TopEdgeLabeling V K) (d : K) : Prop :=
  ∃ P : K → Set V,
    (∀ v : V, ∃! i : K, v ∈ P i) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y) (i : K), x ∈ P i → y ∈ P i → C.get x y h = d ∨ C.get x y h = i) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y) (i j : K), i ≠ j → x ∈ P i → y ∈ P j → C.get x y h = d)

/-- Definitional unfolding of `IsDominantColorPartition`. -/
theorem isDominantColorPartition_def (C : SimpleGraph.TopEdgeLabeling V K) (d : K) :
    IsDominantColorPartition C d = (∃ P : K → Set V, (∀ v : V, ∃! i : K, v ∈ P i) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y) (i : K), x ∈ P i → y ∈ P i → C.get x y h = d ∨ C.get x y h = i) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y) (i j : K), i ≠ j → x ∈ P i → y ∈ P j → C.get x y h = d)) := by rfl

/-- Equivalence between `IsDominantColorPartition C d` and `IsDominantColor C d`. -/
theorem isDominantColorPartition_iff_isDominantColor (C : SimpleGraph.TopEdgeLabeling V K)
    (d : K) : IsDominantColorPartition C d ↔ IsDominantColor C d := by
  classical
  constructor
  · rintro ⟨P, hpart, hwithin, hcross⟩ j₁ j₂ hj₁ hj₂ hne
    rw [Set.disjoint_left]; rintro v ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hw₁ hw₂
    obtain ⟨hvw₁, hc₁⟩ := hw₁; obtain ⟨hvw₂, hc₂⟩ := hw₂
    obtain ⟨i, hi, _⟩ := hpart v; obtain ⟨k₁, hk₁, _⟩ := hpart w₁; obtain ⟨k₂, hk₂, _⟩ := hpart w₂
    have hik₁ : i = k₁ := by
      by_contra hne'; exact hj₁ (hc₁.symm.trans (hcross hvw₁ i k₁ hne' hi hk₁))
    have hik₂ : i = k₂ := by
      by_contra hne'; exact hj₂ (hc₂.symm.trans (hcross hvw₂ i k₂ hne' hi hk₂))
    subst hik₁ hik₂
    rcases hwithin hvw₁ i hi hk₁ with hcd | hci
    · exact hj₁ (hc₁.symm.trans hcd)
    · rcases hwithin hvw₂ i hi hk₂ with hcd2 | hci2
      · exact hj₂ (hc₂.symm.trans hcd2)
      · exact hne (hc₁.symm.trans (hci.trans (hci2.symm.trans hc₂)))
  · intro hdom
    let P : K → Set V := fun i ↦
      if i = d then {v : V | ∀ c ≠ d, v ∉ colorIncidentVerts C c} else colorIncidentVerts C i
    refine ⟨P, fun v ↦ ?_, fun x y hxy i hx hy ↦ ?_, fun x y hxy i j hij hx hy ↦ ?_⟩
    · by_cases hv : ∃ c ≠ d, v ∈ colorIncidentVerts C c
      · obtain ⟨c, hcd, hvc⟩ := hv
        refine ⟨c, by simp [P, hcd, hvc], fun i hi ↦ ?_⟩
        by_cases hid : i = d
        · simp only [P, hid, ite_true, Set.mem_ofPred_eq] at hi; exact (hi c hcd hvc).elim
        · simp only [P, hid, ite_false] at hi
          by_contra hne; exact Set.disjoint_left.mp (hdom hid hcd hne) hi hvc
      · push Not at hv
        refine ⟨d, by simp only [P, ite_true, Set.mem_ofPred_eq]; exact hv, fun i hi ↦ ?_⟩
        by_contra hid; simp only [P, hid, ite_false] at hi; exact hv i hid hi
    · by_cases hid : i = d
      · subst hid; simp only [P, ite_true, Set.mem_ofPred_eq] at hx
        by_contra hc
        exact hx (C.get x y hxy) (fun h ↦ hc (Or.inl h))
          ⟨y, (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩
      · simp only [P, hid, ite_false] at hx
        by_cases hc : C.get x y hxy = d
        · exact Or.inl hc
        · right; by_contra hne
          exact Set.disjoint_left.mp (hdom hc hid hne)
            ⟨y, (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩ hx
    · by_contra hc
      have hmx : x ∈ colorIncidentVerts C (C.get x y hxy) :=
        ⟨y, (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩
      have hmy : y ∈ colorIncidentVerts C (C.get x y hxy) :=
        ⟨x, (SimpleGraph.TopEdgeLabeling.labelGraph_adj y x).mpr
          ⟨hxy.symm, (C.get_comm y x hxy).symm⟩⟩
      by_cases hid : i = d
      · subst hid; simp only [P, ite_true, Set.mem_ofPred_eq] at hx; exact hx _ hc hmx
      · by_cases hjd : j = d
        · subst hjd; simp only [P, ite_true, Set.mem_ofPred_eq] at hy; exact hy _ hc hmy
        · simp only [P, hid, hjd, ite_false] at hx hy
          have hi' : C.get x y hxy = i := by
            by_contra hne; exact Set.disjoint_left.mp (hdom hc hid hne) hmx hx
          have hj' : C.get x y hxy = j := by
            by_contra hne; exact Set.disjoint_left.mp (hdom hc hjd hne) hmy hy
          exact hij (hi'.symm.trans hj')

/-- In an exact labeling with a dominant-color partition, `2 ≤ (P j).ncard` for every `j ≠ d`. -/
theorem two_le_ncard_parts_of_isDominantColorPartition [Finite V]
    {C : SimpleGraph.TopEdgeLabeling V K} {d : K} (hC : IsExactEdgeLabeling C)
    {P : K → Set V} (hpart : ∀ v : V, ∃! i : K, v ∈ P i)
    (hwithin : ∀ ⦃x y : V⦄ (h : x ≠ y) (i : K),
      x ∈ P i → y ∈ P i → C.get x y h = d ∨ C.get x y h = i)
    (hcross : ∀ ⦃x y : V⦄ (h : x ≠ y) (i j : K), i ≠ j → x ∈ P i → y ∈ P j → C.get x y h = d)
    {j : K} (hj : j ≠ d) : 2 ≤ (P j).ncard := by
  have hsub : colorIncidentVerts C j ⊆ P j := by
    rintro v ⟨w, hvw⟩
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hvw
    obtain ⟨hneq, hc⟩ := hvw; obtain ⟨i, hi, _⟩ := hpart v; obtain ⟨k, hk, _⟩ := hpart w
    have hik : i = k := by by_contra hne; exact hj (hc.symm.trans (hcross hneq i k hne hi hk))
    subst hik
    rcases hwithin hneq i hi hk with hcd | hci
    · exact (hj (hc.symm.trans hcd)).elim
    · rw [← hc, hci]; exact hi
  exact (two_le_ncard_colorIncidentVerts_of_surjective hC j).trans
    (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- The $3$-color structural template $G_1(n)$ for rainbow $K_{1,3}$-free colorings. -/
def IsG1Coloring (C : SimpleGraph.TopEdgeLabeling V K) : Prop :=
  ∃ (σ : Fin 3 ≃ K) (P : Fin 3 → Set V),
    (∀ v : V, ∃! i : Fin 3, v ∈ P i) ∧
    (∃ i j : Fin 3, i ≠ j ∧ (P i).Nonempty ∧ (P j).Nonempty) ∧
    (∀ (i : Fin 3) ⦃x y : V⦄ (h : x ≠ y), x ∈ P i → y ∈ P (i + 1) → C.get x y h = σ i) ∧
    (∀ (i : Fin 3) ⦃x y : V⦄ (h : x ≠ y),
      x ∈ P (i + 1) → y ∈ P (i + 1) → C.get x y h = σ i ∨ C.get x y h = σ (i + 1))

/-- Definitional unfolding of `IsG1Coloring`. -/
theorem isG1Coloring_def (C : SimpleGraph.TopEdgeLabeling V K) :
    IsG1Coloring C = (∃ (σ : Fin 3 ≃ K) (P : Fin 3 → Set V),
      (∀ v : V, ∃! i : Fin 3, v ∈ P i) ∧
      (∃ i j : Fin 3, i ≠ j ∧ (P i).Nonempty ∧ (P j).Nonempty) ∧
      (∀ (i : Fin 3) ⦃x y : V⦄ (h : x ≠ y), x ∈ P i → y ∈ P (i + 1) → C.get x y h = σ i) ∧
      (∀ (i : Fin 3) ⦃x y : V⦄ (h : x ≠ y),
        x ∈ P (i + 1) → y ∈ P (i + 1) → C.get x y h = σ i ∨ C.get x y h = σ (i + 1))) := by rfl

/-- Equivalence characterization of `IsG1Coloring`. -/
@[simp, grind =]
theorem isG1Coloring_iff {C : SimpleGraph.TopEdgeLabeling V K} :
    IsG1Coloring C ↔ ∃ (σ : Fin 3 ≃ K) (P : Fin 3 → Set V),
      (∀ v : V, ∃! i : Fin 3, v ∈ P i) ∧
      (∃ i j : Fin 3, i ≠ j ∧ (P i).Nonempty ∧ (P j).Nonempty) ∧
      (∀ (i : Fin 3) ⦃x y : V⦄ (h : x ≠ y), x ∈ P i → y ∈ P (i + 1) → C.get x y h = σ i) ∧
      (∀ (i : Fin 3) ⦃x y : V⦄ (h : x ≠ y),
        x ∈ P (i + 1) → y ∈ P (i + 1) → C.get x y h = σ i ∨ C.get x y h = σ (i + 1)) := by rfl

/-- `IsG1Coloring` is invariant under a bijection of the color palette. -/
theorem isG1Coloring_compRight_of_equiv (C : SimpleGraph.TopEdgeLabeling V K) (e : K ≃ K') :
    IsG1Coloring (C.compRight e) ↔ IsG1Coloring C := by
  constructor
  · rintro ⟨σ, P, hpart, hne, hcross, hwithin⟩
    refine ⟨σ.trans e.symm, P, hpart, hne,
      fun i _ _ h hx hy ↦ e.eq_symm_apply.mpr (hcross i h hx hy),
      fun i _ _ h hx hy ↦ (hwithin i h hx hy).imp
        (fun h1 ↦ e.eq_symm_apply.mpr h1) (fun h2 ↦ e.eq_symm_apply.mpr h2)⟩
  · rintro ⟨σ, P, hpart, hne, hcross, hwithin⟩
    refine ⟨σ.trans e, P, hpart, hne,
      fun i _ _ h hx hy ↦ by simp [SimpleGraph.EdgeLabeling.compRight_get, hcross i h hx hy],
      fun i _ _ h hx hy ↦ (hwithin i h hx hy).imp
        (fun h1 ↦ by simp [SimpleGraph.EdgeLabeling.compRight_get, h1])
        (fun h2 ↦ by simp [SimpleGraph.EdgeLabeling.compRight_get, h2])⟩

/-- Thomason–Wagner case `(c)`: `K_V - a` is monochromatic for some vertex `a : V`. -/
def IsNearlyMonochromatic (C : SimpleGraph.TopEdgeLabeling V K) : Prop :=
  ∃ (a : V) (c₁ : K), ∀ ⦃x y : V⦄ (h : x ≠ y), x ≠ a → y ≠ a → C.get x y h = c₁

/-- Definitional unfolding of `IsNearlyMonochromatic`. -/
theorem isNearlyMonochromatic_def (C : SimpleGraph.TopEdgeLabeling V K) :
    IsNearlyMonochromatic C =
      (∃ (a : V) (c₁ : K), ∀ ⦃x y : V⦄ (h : x ≠ y), x ≠ a → y ≠ a → C.get x y h = c₁) := by rfl

/-- Characterization of `IsNearlyMonochromatic`. -/
@[simp, grind =]
theorem isNearlyMonochromatic_iff {C : SimpleGraph.TopEdgeLabeling V K} :
    IsNearlyMonochromatic C ↔
      ∃ (a : V) (c₁ : K), ∀ ⦃x y : V⦄ (h : x ≠ y), x ≠ a → y ≠ a → C.get x y h = c₁ := by rfl

/-- Thomason–Wagner case `(d)`: distinct vertices `a, b, c` and distinct colors `c₁, c₂, c₃, c₄`
such that `E^{c₂} = {ab}`, `E^{c₃} = {ac}`, `E^{c₄}` contains `bc` plus perhaps edges incident
with `a`, and every other edge has color `c₁`. -/
def IsP5TypeD (C : SimpleGraph.TopEdgeLabeling V K) : Prop :=
  ∃ (a b c : V) (c₁ c₂ c₃ c₄ : K),
    [a, b, c].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₂ ↔ s(x, y) = s(a, b)) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₃ ↔ s(x, y) = s(a, c)) ∧
    (∀ (hbc : b ≠ c), C.get b c hbc = c₄) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₄ → s(x, y) = s(b, c) ∨ x = a ∨ y = a) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K))

/-- Definitional unfolding of `IsP5TypeD`. -/
theorem isP5TypeD_def (C : SimpleGraph.TopEdgeLabeling V K) :
    IsP5TypeD C = (∃ (a b c : V) (c₁ c₂ c₃ c₄ : K),
      [a, b, c].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₂ ↔ s(x, y) = s(a, b)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₃ ↔ s(x, y) = s(a, c)) ∧
      (∀ (hbc : b ≠ c), C.get b c hbc = c₄) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₄ → s(x, y) = s(b, c) ∨ x = a ∨ y = a) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K))) := by rfl

/-- Characterization of `IsP5TypeD`. -/
@[simp, grind =]
theorem isP5TypeD_iff {C : SimpleGraph.TopEdgeLabeling V K} :
    IsP5TypeD C ↔ ∃ (a b c : V) (c₁ c₂ c₃ c₄ : K),
      [a, b, c].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₂ ↔ s(x, y) = s(a, b)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₃ ↔ s(x, y) = s(a, c)) ∧
      (∀ (hbc : b ≠ c), C.get b c hbc = c₄) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₄ → s(x, y) = s(b, c) ∨ x = a ∨ y = a) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K)) := by rfl

/-- Thomason–Wagner case `(e)`: distinct vertices `a, b, c, d` and distinct colors `c₁, c₂, c₃, c₄`
such that `{ab} ⊆ E^{c₂} ⊆ {ab, cd}`, `E^{c₃} = {ac, bd}`, `E^{c₄} = {ad, bc}`, and every other
edge has color `c₁`. -/
def IsP5TypeE (C : SimpleGraph.TopEdgeLabeling V K) : Prop :=
  ∃ (a b c d : V) (c₁ c₂ c₃ c₄ : K),
    [a, b, c, d].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
    (∀ (hab : a ≠ b), C.get a b hab = c₂) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₂ → s(x, y) = s(a, b) ∨ s(x, y) = s(c, d)) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y),
      C.get x y h = c₃ ↔ s(x, y) = s(a, c) ∨ s(x, y) = s(b, d)) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y),
      C.get x y h = c₄ ↔ s(x, y) = s(a, d) ∨ s(x, y) = s(b, c)) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K))

/-- Definitional unfolding of `IsP5TypeE`. -/
theorem isP5TypeE_def (C : SimpleGraph.TopEdgeLabeling V K) :
    IsP5TypeE C = (∃ (a b c d : V) (c₁ c₂ c₃ c₄ : K),
      [a, b, c, d].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
      (∀ (hab : a ≠ b), C.get a b hab = c₂) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₂ → s(x, y) = s(a, b) ∨ s(x, y) = s(c, d)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₃ ↔ s(x, y) = s(a, c) ∨ s(x, y) = s(b, d)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₄ ↔ s(x, y) = s(a, d) ∨ s(x, y) = s(b, c)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K))) := by rfl

/-- Characterization of `IsP5TypeE`. -/
@[simp, grind =]
theorem isP5TypeE_iff {C : SimpleGraph.TopEdgeLabeling V K} :
    IsP5TypeE C ↔ ∃ (a b c d : V) (c₁ c₂ c₃ c₄ : K),
      [a, b, c, d].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
      (∀ (hab : a ≠ b), C.get a b hab = c₂) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₂ → s(x, y) = s(a, b) ∨ s(x, y) = s(c, d)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₃ ↔ s(x, y) = s(a, c) ∨ s(x, y) = s(b, d)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₄ ↔ s(x, y) = s(a, d) ∨ s(x, y) = s(b, c)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K)) := by rfl

/-- Thomason–Wagner case `(f)`: `V = {a, b, c, d, e}` of size `5` and distinct colors
`c₁, c₂, c₃, c₄` with `E^{c₁} = {ad, ae, bc}`, `E^{c₂} = {bd, be, ac}`, `E^{c₃} = {cd, ce, ab}`,
and `E^{c₄} = {de}`. -/
def IsP5TypeF (C : SimpleGraph.TopEdgeLabeling V K) : Prop :=
  ∃ (a b c d e : V) (c₁ c₂ c₃ c₄ : K),
    [a, b, c, d, e].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
    (∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y),
      C.get x y h = c₁ ↔
        s(x, y) = s(a, d) ∨ s(x, y) = s(a, e) ∨ s(x, y) = s(b, c)) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y),
      C.get x y h = c₂ ↔
        s(x, y) = s(b, d) ∨ s(x, y) = s(b, e) ∨ s(x, y) = s(a, c)) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y),
      C.get x y h = c₃ ↔
        s(x, y) = s(c, d) ∨ s(x, y) = s(c, e) ∨ s(x, y) = s(a, b)) ∧
    (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₄ ↔ s(x, y) = s(d, e))

/-- Definitional unfolding of `IsP5TypeF`. -/
theorem isP5TypeF_def (C : SimpleGraph.TopEdgeLabeling V K) :
    IsP5TypeF C = (∃ (a b c d e : V) (c₁ c₂ c₃ c₄ : K),
      [a, b, c, d, e].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
      (∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₁ ↔
          s(x, y) = s(a, d) ∨ s(x, y) = s(a, e) ∨ s(x, y) = s(b, c)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₂ ↔
          s(x, y) = s(b, d) ∨ s(x, y) = s(b, e) ∨ s(x, y) = s(a, c)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₃ ↔
          s(x, y) = s(c, d) ∨ s(x, y) = s(c, e) ∨ s(x, y) = s(a, b)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₄ ↔ s(x, y) = s(d, e))) := by rfl

/-- Characterization of `IsP5TypeF`. -/
@[simp, grind =]
theorem isP5TypeF_iff {C : SimpleGraph.TopEdgeLabeling V K} :
    IsP5TypeF C ↔ ∃ (a b c d e : V) (c₁ c₂ c₃ c₄ : K),
      [a, b, c, d, e].Nodup ∧ [c₁, c₂, c₃, c₄].Nodup ∧
      (∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₁ ↔
          s(x, y) = s(a, d) ∨ s(x, y) = s(a, e) ∨ s(x, y) = s(b, c)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₂ ↔
          s(x, y) = s(b, d) ∨ s(x, y) = s(b, e) ∨ s(x, y) = s(a, c)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y),
        C.get x y h = c₃ ↔
          s(x, y) = s(c, d) ∨ s(x, y) = s(c, e) ∨ s(x, y) = s(a, b)) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h = c₄ ↔ s(x, y) = s(d, e)) := by rfl

end ColoringTemplates

end Papers.arxiv_2601_13944
