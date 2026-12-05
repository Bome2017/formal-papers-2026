module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Aboulker, Martin Milanič, Peter
   Muršič, Miguel A. Pizaña, "There are no nontrivial chordal square-complementary graphs",
   arXiv:2609.28702, https://arxiv.org/abs/2609.28702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28702.Defs
public import Papers.arxiv_2609_28702.RadiusDiameter

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic

/-!
# Domination, Twins, Chordality, and Distance-Hereditary Obstructions for Squco Graphs

Formalization under standard Lean axioms of Section 3 of
`chordal-squco.tex` (`arXiv:2609.28702`): dominating pairs in
square-complementary (`squco`) graphs, nonexistence of dominated vertices, true twins, simplicial
vertices, pendant vertices, chordal nontrivial squco graphs, twin vertices in minimal nontrivial
squco graphs, and distance-hereditary nontrivial squco graphs.

## Main declarations

- `Papers.arxiv_2609_28702.IsDomPair.isFalseDomPair_compl_graphPower_two`,
  `Papers.arxiv_2609_28702.IsSquco.not_isTrueDomPair`,
  `Papers.arxiv_2609_28702.IsSquco.domPair_spec`: every dominating pair of a squco graph is a
  false dominating pair in `(G.graphPower 2)ᶜ`, and no finite squco graph has a true dominating
  pair.
- `Papers.arxiv_2609_28702.IsSquco.not_isDominated`,
  `Papers.arxiv_2609_28702.IsSquco.not_areTrueTwins`,
  `Papers.arxiv_2609_28702.IsSquco.not_isSimplicial`,
  `Papers.arxiv_2609_28702.IsSquco.not_isPendant`,
  `Papers.arxiv_2609_28702.IsSquco.not_isDominated_not_areTrueTwins_not_isSimplicial`:
  structural exclusions for finite squco graphs.
- `Papers.arxiv_2609_28702.IsSquco.not_isChordal`: no finite nontrivial squco graph is chordal.
- `Papers.arxiv_2609_28702.AreFalseTwins.compl_graphPower_two`,
  `Papers.arxiv_2609_28702.IsSquco.hasTwin_compl_graphPower_two_iff`,
  `Papers.arxiv_2609_28702.IsSquco.twinSet_compl_graphPower_two_eq`: preservation of false
  twins and equality of twin sets between `G` and `(G.graphPower 2)ᶜ`.
- `Papers.arxiv_2609_28702.IsMinimalNontrivialSquco.not_hasTwin`,
  `Papers.arxiv_2609_28702.IsMinimalNontrivialSquco.not_hasTwinPair`: minimal nontrivial finite
  squco graphs have no twin vertices.
- `Papers.arxiv_2609_28702.IsSquco.not_isDistanceHereditary`: no finite nontrivial squco graph
  is distance-hereditary.
- `Papers.arxiv_2609_28702.not_isChordal_cycleGraph_seven`,
  `Papers.arxiv_2609_28702.not_isDistanceHereditary_cycleGraph_seven`,
  `Papers.arxiv_2609_28702.not_isSimplicial_cycleGraph_seven`,
  `Papers.arxiv_2609_28702.not_hasTwinPair_cycleGraph_seven`: concrete non-vacuity checks on
  `cycleGraph 7`.

## Source correspondence

- `chordal-squco.tex` (Section 3, lines 182–267:
  `\label{lem:notruedompairs}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28702

open SimpleGraph

/-! ### 1. Dominating Pairs and Structural Exclusions -/

section DominatingPairs

private lemma metricBall_two_subset_of_isDominatedBy {V : Type*} {G : SimpleGraph V} {x y : V}
    (hdom : G.IsDominatedBy x y) : G.metricBall x 2 ⊆ G.metricBall y 2 := by
  intro z hz
  rw [isDominatedBy_iff] at hdom
  rw [mem_metricBall_iff] at hz ⊢
  rcases edist_le_two_iff.mp hz with rfl | hxz | ⟨w, hxw, hwz⟩
  · have hx : x ∈ G.closedNeighborSet y := hdom (G.self_mem_closedNeighborSet x)
    rcases (G.mem_closedNeighborSet y x).mp hx with rfl | hyx
    · simp
    · exact edist_le_two_iff.mpr (Or.inr (Or.inl hyx))
  · have hz' : z ∈ G.closedNeighborSet y :=
      hdom ((G.mem_closedNeighborSet x z).mpr (Or.inr hxz))
    rcases (G.mem_closedNeighborSet y z).mp hz' with rfl | hyz
    · simp
    · exact edist_le_two_iff.mpr (Or.inr (Or.inl hyz))
  · have hw : w ∈ G.closedNeighborSet y :=
      hdom ((G.mem_closedNeighborSet x w).mpr (Or.inr hxw))
    rcases (G.mem_closedNeighborSet y w).mp hw with rfl | hyw
    · exact edist_le_two_iff.mpr (Or.inr (Or.inl hwz))
    · exact edist_le_two_iff.mpr (Or.inr (Or.inr ⟨w, hyw, hwz⟩))

private lemma metricBall_two_subset_of_neighborSet_subset {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) {x y : V}
    (hsub : G.neighborSet x ⊆ G.neighborSet y) :
    G.metricBall x 2 ⊆ G.metricBall y 2 := by
  intro z hz
  rw [mem_metricBall_iff] at hz ⊢
  rcases edist_le_two_iff.mp hz with rfl | hxz | ⟨w, hxw, hwz⟩
  · obtain ⟨u, hux⟩ := exists_ne x
    obtain ⟨w, hxw⟩ := (hconn x u).nonempty_neighborSet_left hux.symm
    have hyw : G.Adj y w := (G.mem_neighborSet y w).mp (hsub ((G.mem_neighborSet x w).mpr hxw))
    exact edist_le_two_iff.mpr (Or.inr (Or.inr ⟨w, hyw, hxw.symm⟩))
  · have hyz : G.Adj y z := (G.mem_neighborSet y z).mp (hsub ((G.mem_neighborSet x z).mpr hxz))
    exact edist_le_two_iff.mpr (Or.inr (Or.inl hyz))
  · have hyw : G.Adj y w := (G.mem_neighborSet y w).mp (hsub ((G.mem_neighborSet x w).mpr hxw))
    exact edist_le_two_iff.mpr (Or.inr (Or.inr ⟨w, hyw, hwz⟩))

/-- Every dominating pair (true or false) in a squco graph `G` is a false dominating pair in
`(G.graphPower 2)ᶜ`. -/
theorem IsDomPair.isFalseDomPair_compl_graphPower_two {V : Type*} {G : SimpleGraph V}
    {p : Sym2 V} (hG : IsSquco G) (hp : IsDomPair G p) :
    IsFalseDomPair ((G.graphPower 2)ᶜ) p := by
  rw [isDomPair_iff] at hp
  rcases hp with ht | hf
  · rw [isTrueDomPair_iff] at ht
    rcases ht with ⟨x, y, rfl, hne, hdom⟩
    rw [isFalseDomPair_iff]
    refine ⟨y, x, Sym2.eq_swap, hne.symm, metricBall_two_subset_iff.mp ?_⟩
    exact metricBall_two_subset_of_isDominatedBy hdom
  · rw [isFalseDomPair_iff] at hf
    rcases hf with ⟨x, y, rfl, hne, hsub⟩
    let _ : Nontrivial V := ⟨⟨x, y, hne⟩⟩
    have hconn : G.Connected := hG.connected
    rw [isFalseDomPair_iff]
    refine ⟨y, x, Sym2.eq_swap, hne.symm, metricBall_two_subset_iff.mp ?_⟩
    exact metricBall_two_subset_of_neighborSet_subset hconn hsub

/-- No finite square-complementary graph contains a true dominating pair. -/
theorem IsSquco.not_isTrueDomPair {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsSquco G)
    (p : Sym2 V) : ¬ IsTrueDomPair G p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro hp
  obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hG
  let FG : Finset (Sym2 V) := Finset.univ.filter (IsFalseDomPair G)
  let FH : Finset (Sym2 V) := Finset.univ.filter (IsFalseDomPair ((G.graphPower 2)ᶜ))
  have hcard : FG.card = FH.card := by
    refine Finset.card_bij (fun q _ ↦ q.map e) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ Sym2.map.injective e.injective h) (fun r hr ↦ ?_)
    · simp only [FG, FH, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact (isFalseDomPair_map_iff e q).mpr hq
    · refine ⟨r.map e.symm, ?_, ?_⟩
      · simp only [FG, FH, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hr' : IsFalseDomPair ((G.graphPower 2)ᶜ) ((r.map e.symm).map e) := by
          rw [Sym2.map_map]
          simpa [e.apply_symm_apply] using hr
        exact (isFalseDomPair_map_iff e (r.map e.symm)).mp hr'
      · rw [Sym2.map_map]
        simp [e.apply_symm_apply]
  have hsub : FG ⊆ FH := by
    intro q hq
    simp only [FG, FH, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact IsDomPair.isFalseDomPair_compl_graphPower_two hG (isDomPair_iff.mpr (Or.inr hq))
  have hp_mem : p ∈ FH := by
    simp only [FH, Finset.mem_filter, Finset.mem_univ, true_and]
    exact IsDomPair.isFalseDomPair_compl_graphPower_two hG (isDomPair_iff.mpr (Or.inl hp))
  have hp_notMem : p ∉ FG := by
    simp only [FG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.not_isFalseDomPair
  have hlt : FG.card < FH.card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hp_notMem (hEq ▸ hp_mem)⟩)
  omega

/-- Combined dominating-pair property for a finite squco graph `G`: every dominating pair in `G`
is a false dominating pair in `(G.graphPower 2)ᶜ`, and `G` contains no true dominating pairs. -/
theorem IsSquco.domPair_spec {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsSquco G) :
    (∀ p : Sym2 V, IsDomPair G p → IsFalseDomPair ((G.graphPower 2)ᶜ) p) ∧
      (∀ p : Sym2 V, ¬ IsTrueDomPair G p) :=
  ⟨fun _ hp ↦ hp.isFalseDomPair_compl_graphPower_two hG, hG.not_isTrueDomPair⟩

/-- No vertex of a finite squco graph is dominated. -/
theorem IsSquco.not_isDominated {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsSquco G)
    (x : V) : ¬ G.IsDominated x := by
  intro hx
  obtain ⟨p, hp⟩ := IsDominated.exists_isTrueDomPair hx
  exact hG.not_isTrueDomPair p hp

/-- No finite squco graph contains a pair of true twins. -/
theorem IsSquco.not_areTrueTwins {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsSquco G)
    {x y : V} : ¬ G.AreTrueTwins x y :=
  fun h ↦ hG.not_isTrueDomPair s(x, y) (AreTrueTwins.isTrueDomPair h)

/-- No finite nontrivial squco graph contains a simplicial vertex. -/
theorem IsSquco.not_isSimplicial {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsSquco G) (x : V) : ¬ G.IsSimplicial x :=
  fun hx ↦ hG.not_isDominated x (hx.isDominated_of_connected hG.connected)

/-- No finite squco graph contains a pendant vertex. -/
theorem IsSquco.not_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSquco G) (x : V) : ¬ G.IsPendant x :=
  fun hx ↦ hG.not_isDominated x hx.isDominated

/-- Every finite nontrivial squco graph has no dominated vertices, no true twins, and no
simplicial vertices. -/
theorem IsSquco.not_isDominated_not_areTrueTwins_not_isSimplicial {V : Type*} [Finite V]
    [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    (∀ x : V, ¬ G.IsDominated x) ∧ (∀ x y : V, ¬ G.AreTrueTwins x y) ∧
      (∀ x : V, ¬ G.IsSimplicial x) :=
  ⟨hG.not_isDominated, fun _ _ ↦ hG.not_areTrueTwins, hG.not_isSimplicial⟩

/-- No finite nontrivial square-complementary graph is chordal. -/
theorem IsSquco.not_isChordal {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsSquco G) : ¬ G.IsChordal := by
  intro hc
  obtain ⟨s, hs⟩ := hc.exists_isSimplicial
  exact hG.not_isSimplicial s hs

end DominatingPairs

/-! ### 2. False Twins and Distance-Hereditary Obstruction -/

section TwinsAndDistanceHereditary

/-- False twin vertices in a connected nontrivial graph `G` remain false twins in
`(G.graphPower 2)ᶜ`. -/
theorem AreFalseTwins.compl_graphPower_two {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V} (h : G.AreFalseTwins x y) :
    ((G.graphPower 2)ᶜ).AreFalseTwins x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [areFalseTwins_iff]
    exact ⟨((G.graphPower 2)ᶜ).loopless.irrefl x, fun _ ↦ Iff.rfl⟩
  · have hsub₁ : G.neighborSet x ⊆ G.neighborSet y := fun w hw ↦
      (G.mem_neighborSet y w).mpr ((h.adj_iff w).mp ((G.mem_neighborSet x w).mp hw))
    have hsub₂ : G.neighborSet y ⊆ G.neighborSet x := fun w hw ↦
      (G.mem_neighborSet x w).mpr ((h.adj_iff w).mpr ((G.mem_neighborSet y w).mp hw))
    have hball₁ : G.metricBall x 2 ⊆ G.metricBall y 2 :=
      metricBall_two_subset_of_neighborSet_subset hconn hsub₁
    have hball₂ : G.metricBall y 2 ⊆ G.metricBall x 2 :=
      metricBall_two_subset_of_neighborSet_subset hconn hsub₂
    have hnb_eq : ((G.graphPower 2)ᶜ).neighborSet x = ((G.graphPower 2)ᶜ).neighborSet y :=
      Set.Subset.antisymm (metricBall_two_subset_iff.mp hball₂)
        (metricBall_two_subset_iff.mp hball₁)
    have hx_mem : x ∈ G.metricBall y 2 := hball₁ (G.self_mem_metricBall x 2)
    have hnadj : ¬ ((G.graphPower 2)ᶜ).Adj x y := by
      rw [compl_graphPower_two_adj_iff, not_le]
      exact lt_of_le_of_lt (G.edist_comm ▸ (mem_metricBall_iff.mp hx_mem)) (by decide)
    rw [areFalseTwins_iff]
    refine ⟨hnadj, fun w ↦ ?_⟩
    have hmem := Set.ext_iff.mp hnb_eq w
    simpa only [mem_neighborSet] using hmem

private lemma areFalseTwins_refl {V : Type*} (G : SimpleGraph V) (x : V) :
    G.AreFalseTwins x x :=
  (areFalseTwins_iff G x x).mpr ⟨G.loopless.irrefl x, fun _ ↦ Iff.rfl⟩

private lemma areFalseTwins_trans {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.AreFalseTwins x y) (hyz : G.AreFalseTwins y z) : G.AreFalseTwins x z := by
  rw [areFalseTwins_iff]
  refine ⟨fun hxz ↦ hyz.not_adj ((hxy.adj_iff z).mp hxz), fun w ↦ ?_⟩
  exact (hxy.adj_iff w).trans (hyz.adj_iff w)

private lemma areFalseTwins_iso_iff {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsSquco G) (e : (G.graphPower 2)ᶜ ≃g G) (u v : V) :
    G.AreFalseTwins (e u) (e v) ↔ G.AreFalseTwins u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let SG : Finset (V × V) := Finset.univ.filter fun p ↦ G.AreFalseTwins p.1 p.2
  let SH : Finset (V × V) := Finset.univ.filter fun p ↦ ((G.graphPower 2)ᶜ).AreFalseTwins p.1 p.2
  have hsub : SG ⊆ SH := by
    intro p hp
    simp only [SG, SH, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact AreFalseTwins.compl_graphPower_two hG.connected hp
  have hcard : SG.card = SH.card := by
    refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [SG, SH, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hp' : G.AreFalseTwins (e (e.symm p.1)) (e (e.symm p.2)) := by
        simpa [e.apply_symm_apply] using hp
      exact e.areFalseTwins_iff.mp hp'
    · ext
      · exact e.symm.injective (congrArg Prod.fst h)
      · exact e.symm.injective (congrArg Prod.snd h)
    · refine ⟨(e q.1, e q.2), ?_, by simp⟩
      simp only [SG, SH, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact e.areFalseTwins_iff.mpr hq
  have hEq : SG = SH := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hmem : (u, v) ∈ SH ↔ (u, v) ∈ SG := by rw [hEq]
  simp only [SG, SH, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact e.areFalseTwins_iff.trans hmem

/-- In any finite nontrivial squco graph `G`, a vertex is a twin in `(G.graphPower 2)ᶜ` if and
only if it is a twin in `G`. -/
theorem IsSquco.hasTwin_compl_graphPower_two_iff {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : IsSquco G) (x : V) :
    ((G.graphPower 2)ᶜ).HasTwin x ↔ G.HasTwin x := by
  obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hG
  have hsqH : IsSquco ((G.graphPower 2)ᶜ) := (isSquco_congr e).mp hG
  rw [hasTwin_iff, hasTwin_iff]
  constructor
  · rintro ⟨y, hxy⟩
    rcases areTwins_iff_areTrueTwins_or_areFalseTwins.mp hxy with ⟨hne, ht | hf⟩
    · exact False.elim (hsqH.not_areTrueTwins ht)
    · have hiff := areFalseTwins_iso_iff hG e.symm x y
      have hfG : G.AreFalseTwins x y := hiff.mp (e.symm.areFalseTwins_iff.mpr hf)
      exact ⟨y, areTwins_iff_areTrueTwins_or_areFalseTwins.mpr ⟨hne, Or.inr hfG⟩⟩
  · rintro ⟨y, hxy⟩
    rcases areTwins_iff_areTrueTwins_or_areFalseTwins.mp hxy with ⟨hne, ht | hf⟩
    · exact False.elim (hG.not_areTrueTwins ht)
    · exact ⟨y, areTwins_iff_areTrueTwins_or_areFalseTwins.mpr
        ⟨hne, Or.inr (AreFalseTwins.compl_graphPower_two hG.connected hf)⟩⟩

/-- In any finite nontrivial squco graph `G`, the sets of twin vertices of `(G.graphPower 2)ᶜ`
and `G` coincide. -/
theorem IsSquco.twinSet_compl_graphPower_two_eq {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : IsSquco G) :
    {x : V | ((G.graphPower 2)ᶜ).HasTwin x} = {x : V | G.HasTwin x} := by
  ext x
  exact hG.hasTwin_compl_graphPower_two_iff x

private def swapIsoOfAreFalseTwins {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : G.AreFalseTwins x y) : G ≃g G where
  toEquiv := Equiv.swap x y
  map_rel_iff' := by
    intro a b
    have h_left (u v : V) : G.Adj (Equiv.swap x y u) v ↔ G.Adj u v := by
      rw [Equiv.swap_apply_def]
      split_ifs with hux huy
      · subst hux; exact (hxy.adj_iff v).symm
      · subst huy; exact hxy.adj_iff v
      · rfl
    rw [h_left a (Equiv.swap x y b), G.adj_comm, h_left b a, G.adj_comm]

private def falseTwinRetractHom {V : Type*} {G : SimpleGraph V} {X : Set V}
    (r : V → (Xᶜ : Set V)) (hr_ft : ∀ u : V, G.AreFalseTwins u (r u).1) : G →g G.induce Xᶜ where
  toFun := r
  map_rel' {u v} huv := by
    have h1 : G.Adj (r u).1 v := ((hr_ft u).adj_iff v).mp huv
    have h2 : G.Adj (r u).1 (r v).1 := ((hr_ft v).adj_iff (r u).1).mp h1.symm |>.symm
    exact h2

private lemma image_falseTwinClass_iterate {V : Type*} {G : SimpleGraph V} (φ : Equiv.Perm V)
    (hφ : ∀ u v : V, G.AreFalseTwins (φ u) (φ v) ↔ G.AreFalseTwins u v)
    (u : V) : ∀ k : ℕ,
    (φ^[k]) '' {z : V | G.AreFalseTwins u z} = {z : V | G.AreFalseTwins (φ^[k] u) z}
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply' φ k u, Function.iterate_succ' φ k, Set.image_comp,
      image_falseTwinClass_iterate φ hφ u k]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hφ _ _).mpr hz
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      have hw' : G.AreFalseTwins (φ (φ^[k] u)) (φ (φ.symm w)) := by
        simpa [φ.apply_symm_apply] using hw
      exact (hφ _ _).mp hw'

private lemma areFalseTwins_iterate {V : Type*} {G : SimpleGraph V} (φ : Equiv.Perm V)
    (hφ : ∀ u v : V, G.AreFalseTwins (φ u) (φ v) ↔ G.AreFalseTwins u v)
    {u v : V} (h : G.AreFalseTwins u v) : ∀ k : ℕ,
    G.AreFalseTwins (φ^[k] u) (φ^[k] v)
  | 0 => h
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hφ _ _).mpr (areFalseTwins_iterate φ hφ h k)

/-- A minimal nontrivial finite square-complementary graph has no twin vertices. -/
theorem IsMinimalNontrivialSquco.not_hasTwin {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimalNontrivialSquco G) (x : V) : ¬ G.HasTwin x := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Nontrivial V := hG.nontrivial
  have hsq : IsSquco G := hG.isSquco
  have hconn : G.Connected := hsq.connected
  intro hx
  rw [hasTwin_iff] at hx
  obtain ⟨x', hxx'⟩ := hx
  rw [areTwins_iff_areTrueTwins_or_areFalseTwins] at hxx'
  rcases hxx' with ⟨hne, htrue | hfalse⟩
  · exact hsq.not_areTrueTwins htrue
  · obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hsq
    let φ : (G.graphPower 2)ᶜ ≃g G := e.symm
    let φp : Equiv.Perm V := φ.toEquiv
    have hφ : ∀ u v : V, G.AreFalseTwins (φp u) (φp v) ↔ G.AreFalseTwins u v :=
      areFalseTwins_iso_iff hsq φ
    let T₁ : Set V := {z : V | G.AreFalseTwins x z}
    have hxT₁ : x ∈ T₁ := areFalseTwins_refl G x
    have hx'T₁ : x' ∈ T₁ := hfalse
    have hex : ∃ k : ℕ, 0 < k ∧ (φp^[k]) '' T₁ = T₁ := by
      have hpos : 0 < orderOf φp := orderOf_pos φp
      refine ⟨orderOf φp, hpos, ?_⟩
      have hpow : φp ^ orderOf φp = 1 := pow_orderOf_eq_one φp
      have hiter : ∀ z : V, (φp^[orderOf φp]) z = z := by
        intro z
        change (φp ^ orderOf φp) z = z
        rw [hpow]
        rfl
      ext w
      simp [hiter]
    let s : ℕ := Nat.find hex
    have hs_pos : 0 < s := (Nat.find_spec hex).1
    have hs_eq : (φp^[s]) '' T₁ = T₁ := (Nat.find_spec hex).2
    have hs_min : ∀ k : ℕ, 0 < k → k < s → (φp^[k]) '' T₁ ≠ T₁ :=
      fun k hk1 hk2 hEq ↦ Nat.find_min hex hk2 ⟨hk1, hEq⟩
    have hdisj : ∀ i j : ℕ, i < j → j < s → Disjoint ((φp^[i]) '' T₁) ((φp^[j]) '' T₁) := by
      intro i j hij hjs
      rw [Set.disjoint_left]
      intro z hzi hzj
      rw [image_falseTwinClass_iterate φp hφ x i] at hzi
      rw [image_falseTwinClass_iterate φp hφ x j] at hzj
      have hij_ft : G.AreFalseTwins (φp^[i] x) (φp^[j] x) :=
        areFalseTwins_trans hzi hzj.symm
      have hT_eq : (φp^[i]) '' T₁ = (φp^[j]) '' T₁ := by
        rw [image_falseTwinClass_iterate φp hφ x i, image_falseTwinClass_iterate φp hφ x j]
        ext w
        exact ⟨fun hw ↦ areFalseTwins_trans hij_ft.symm hw,
          fun hw ↦ areFalseTwins_trans hij_ft hw⟩
      have hdecomp : (φp^[j]) '' T₁ = (φp^[i]) '' ((φp^[j - i]) '' T₁) := by
        rw [← Set.image_comp, ← Function.iterate_add, Nat.add_sub_cancel' hij.le]
      rw [hdecomp] at hT_eq
      have hinj : Function.Injective (φp^[i]) := (φp ^ i).injective
      have hsub_eq : T₁ = (φp^[j - i]) '' T₁ := Set.image_injective.mpr hinj hT_eq
      exact hs_min (j - i) (Nat.sub_pos_of_lt hij)
        (lt_of_le_of_lt (Nat.sub_le j i) hjs) hsub_eq.symm
    let y : V := φp^[s] x
    have hyT₁ : y ∈ T₁ := hs_eq ▸ ⟨x, hxT₁, rfl⟩
    have hxy : G.AreFalseTwins x y := hyT₁
    let αIso : G ≃g G := swapIsoOfAreFalseTwins hxy
    let ψIso : (G.graphPower 2)ᶜ ≃g G := φ.trans αIso
    let ψ : Equiv.Perm V := ψIso.toEquiv
    have hψ_apply (z : V) : ψ z = Equiv.swap x y (φp z) := by
      simp [ψ, ψIso, αIso, φp, swapIsoOfAreFalseTwins]
    have hψ_iter : ∀ i : ℕ, i < s → ψ^[i] x = φp^[i] x := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < s := Nat.lt_of_succ_lt hk
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hk', hψ_apply]
        have hz_mem : φp (φp^[k] x) ∈ (φp^[k + 1]) '' T₁ := by
          rw [← Function.iterate_succ_apply' φp k x]
          exact ⟨x, hxT₁, rfl⟩
        have hdisj0 : Disjoint ((φp^[0]) '' T₁) ((φp^[k + 1]) '' T₁) :=
          hdisj 0 (k + 1) (Nat.succ_pos k) hk
        have hz_notT₁ : φp (φp^[k] x) ∉ T₁ := by
          intro hz
          exact Set.disjoint_left.mp hdisj0 (by simpa using hz) hz_mem
        have hnx : φp (φp^[k] x) ≠ x := fun hEq ↦ hz_notT₁ (by rw [hEq]; exact hxT₁)
        have hny : φp (φp^[k] x) ≠ y := fun hEq ↦ hz_notT₁ (by rw [hEq]; exact hyT₁)
        rw [Equiv.swap_apply_of_ne_of_ne hnx hny, ← Function.iterate_succ_apply' φp k x]
    have hψ_s : ψ^[s] x = x := by
      have hs1 : s = (s - 1) + 1 := (Nat.sub_add_cancel hs_pos).symm
      conv_lhs => rw [hs1, Function.iterate_succ_apply']
      rw [hψ_iter (s - 1) (Nat.sub_lt hs_pos Nat.one_pos), hψ_apply,
        ← Function.iterate_succ_apply' φp (s - 1) x, Nat.succ_eq_add_one, ← hs1]
      exact Equiv.swap_apply_right x y
    let X : Set V := {z : V | ∃ i : ℕ, i < s ∧ ψ^[i] x = z}
    have hX_inv : ∀ z : V, ψ z ∈ X ↔ z ∈ X := by
      intro z
      constructor
      · rintro ⟨i, hi, hzi⟩
        by_cases hi0 : i = 0
        · subst hi0
          have hEq : ψ z = ψ (ψ^[s - 1] x) := by
            rw [← Function.iterate_succ_apply' ψ (s - 1) x, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hs_pos, hψ_s, ← hzi]
            rfl
          exact ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos, (ψ.injective hEq).symm⟩
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          have hEq : ψ z = ψ (ψ^[j] x) := by
            rw [← Function.iterate_succ_apply' ψ j x, hzi]
          exact ⟨j, Nat.lt_of_succ_lt hi, (ψ.injective hEq).symm⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases his : i + 1 < s
        · exact ⟨i + 1, his, Function.iterate_succ_apply' ψ i x⟩
        · have his_eq : i + 1 = s := Nat.le_antisymm hi (Nat.le_of_not_lt his)
          refine ⟨0, hs_pos, ?_⟩
          rw [← Function.iterate_succ_apply' ψ i x, Nat.succ_eq_add_one, his_eq, hψ_s]
          rfl
    have hX_compl_inv : ∀ z : V, ψ z ∈ Xᶜ ↔ z ∈ Xᶜ := fun z ↦ not_congr (hX_inv z)
    have h_twin_outside : ∀ i : ℕ, i < s → φp^[i] x' ∈ Xᶜ ∧
        G.AreFalseTwins (φp^[i] x) (φp^[i] x') := by
      intro i hi
      refine ⟨?_, areFalseTwins_iterate φp hφ hfalse i⟩
      rintro ⟨j, hj, hv⟩
      rw [hψ_iter j hj] at hv
      by_cases hij : i = j
      · subst hij
        exact hne ((φp ^ i).injective hv)
      · rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact Set.disjoint_left.mp (hdisj i j hlt hj) ⟨x', hx'T₁, rfl⟩ ⟨x, hxT₁, hv⟩
        · exact Set.disjoint_left.mp (hdisj j i hlt hi) ⟨x, hxT₁, hv⟩ ⟨x', hx'T₁, rfl⟩
    let r : V → (Xᶜ : Set V) := fun u ↦
      if hu : u ∈ Xᶜ then ⟨u, hu⟩
      else
        let h_ex : ∃ v : (Xᶜ : Set V), G.AreFalseTwins u v.1 := by
          have huX : u ∈ X := not_not.mp hu
          rcases huX with ⟨i, hi, rfl⟩
          rw [hψ_iter i hi]
          exact ⟨⟨φp^[i] x', (h_twin_outside i hi).1⟩, (h_twin_outside i hi).2⟩
        Classical.choose h_ex
    have hr_ft : ∀ u : V, G.AreFalseTwins u (r u).1 := by
      intro u
      dsimp only [r]
      split_ifs with hu
      · exact areFalseTwins_refl G u
      · have huX : u ∈ X := not_not.mp hu
        let h_ex : ∃ v : (Xᶜ : Set V), G.AreFalseTwins u v.1 := by
          rcases huX with ⟨i, hi, rfl⟩
          rw [hψ_iter i hi]
          exact ⟨⟨φp^[i] x', (h_twin_outside i hi).1⟩, (h_twin_outside i hi).2⟩
        exact Classical.choose_spec h_ex
    have hr_id : ∀ u : V, ∀ hu : u ∈ Xᶜ, (r u).1 = u := fun u hu ↦ by
      dsimp only [r]
      split_ifs
      rfl
    let rHom : G →g G.induce Xᶜ := falseTwinRetractHom r hr_ft
    have hXc_edist : ∀ a b : (Xᶜ : Set V), (G.induce Xᶜ).edist a b = G.edist a.1 b.1 := by
      intro a b
      refine le_antisymm ?_ ((Embedding.induce Xᶜ).toHom.edist_le a b)
      have h1 : rHom a.1 = a := Subtype.ext (hr_id a.1 a.2)
      have h2 : rHom b.1 = b := Subtype.ext (hr_id b.1 b.2)
      simpa [h1, h2] using rHom.edist_le a.1 b.1
    let ψRes : ((G.induce Xᶜ).graphPower 2)ᶜ ≃g G.induce Xᶜ :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨ψ z, (hX_compl_inv z).mpr hz⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨ψ.symm z,
          (hX_compl_inv (ψ.symm z)).mp (by simpa [ψ.apply_symm_apply] using hz)⟩
        left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply z)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply z)
        map_rel_iff' := by
          intro a b
          rw [compl_graphPower_two_adj_iff, hXc_edist a b, ← compl_graphPower_two_adj_iff]
          change G.Adj (ψIso a.1) (ψIso b.1) ↔ ((G.graphPower 2)ᶜ).Adj a.1 b.1
          exact ψIso.map_adj_iff }
    have hXc_sq : IsSquco (G.induce Xᶜ) :=
      isSquco_iff_iso_compl_graphPower.mpr ⟨ψRes.symm⟩
    have hxX : x ∈ X := ⟨0, hs_pos, rfl⟩
    have hXc_ne_univ : Xᶜ ≠ Set.univ := by
      intro hEq
      have : x ∈ Xᶜ := hEq ▸ Set.mem_univ x
      exact this hxX
    have hXc_not_nt : ¬ Nontrivial (Xᶜ : Set V) :=
      fun hnt ↦ (isMinimalNontrivialSquco_iff.mp hG).2.2 Xᶜ hXc_ne_univ hnt hXc_sq
    have hXc_sub : Subsingleton (Xᶜ : Set V) := not_nontrivial_iff_subsingleton.mp hXc_not_nt
    have hx'Xc : x' ∈ Xᶜ := by
      simpa using (h_twin_outside 0 hs_pos).1
    have hs_one : s = 1 := by
      by_contra hs_ne
      have hs_ge2 : 1 < s := lt_of_le_of_ne hs_pos (Ne.symm hs_ne)
      have h1_mem : φp^[1] x' ∈ Xᶜ := (h_twin_outside 1 hs_ge2).1
      have h1_eq : φp^[1] x' = x' := congrArg Subtype.val
        (Subsingleton.elim ⟨φp^[1] x', h1_mem⟩ ⟨x', hx'Xc⟩)
      have hx'1 : x' ∈ (φp^[1]) '' T₁ := h1_eq ▸ ⟨x', hx'T₁, rfl⟩
      have hx'0 : x' ∈ (φp^[0]) '' T₁ := by simpa using hx'T₁
      exact Set.disjoint_left.mp (hdisj 0 1 Nat.one_pos hs_ge2) hx'0 hx'1
    have hV_two : ∀ z : V, z = x ∨ z = x' := by
      intro z
      by_cases hz : z ∈ X
      · rcases hz with ⟨i, hi, rfl⟩
        have hi0 : i = 0 := by omega
        subst hi0
        exact Or.inl rfl
      · exact Or.inr (congrArg Subtype.val (Subsingleton.elim ⟨z, hz⟩ ⟨x', hx'Xc⟩))
    have huniv : (Finset.univ : Finset V) = {x, x'} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      have hsub : (Finset.univ : Finset V) ⊆ {x, x'} := fun z _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hV_two z
      exact Finset.card_le_card hsub
    have hcard_two : Nat.card V = 2 := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]
    exact not_isSquco_of_card_eq_two hcard_two hsq

/-- A minimal nontrivial finite square-complementary graph contains no twin pair. -/
theorem IsMinimalNontrivialSquco.not_hasTwinPair {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimalNontrivialSquco G) : ¬ G.HasTwinPair := by
  rw [hasTwinPair_iff]
  rintro ⟨u, v, huv⟩
  exact hG.not_hasTwin u (hasTwin_iff.mpr ⟨v, huv⟩)

/-- No finite nontrivial square-complementary graph is distance-hereditary. -/
theorem IsSquco.not_isDistanceHereditary {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : IsSquco G) : ¬ G.IsDistanceHereditary := by
  classical
  intro hdh
  obtain ⟨S, hS_nt, hS_min⟩ := exists_minimalNontrivialSquco_induce hG
  let _ : Fintype S := Fintype.ofFinite S
  let _ : DecidableRel (G.induce S).Adj := Classical.decRel _
  have hntS : Nontrivial S := Set.nontrivial_coe_sort.mpr hS_nt
  have hcard : 2 ≤ Fintype.card S := Fintype.one_lt_card_iff_nontrivial.mpr hntS
  rcases (hdh.induce S).exists_isPendant_or_areTwins hcard with ⟨v, hv⟩ | htw
  · exact hS_min.isSquco.not_isPendant v hv
  · exact hS_min.not_hasTwinPair htw

end TwinsAndDistanceHereditary

/-! ### 3. Concrete Non-Vacuity Checks on `cycleGraph 7` -/

section ConcreteWitnesses

/-- Concrete witness check: `cycleGraph 7` is not chordal. -/
theorem not_isChordal_cycleGraph_seven : ¬ (cycleGraph 7).IsChordal :=
  isSquco_cycleGraph_seven.not_isChordal

/-- Concrete witness check: `cycleGraph 7` is not distance-hereditary. -/
theorem not_isDistanceHereditary_cycleGraph_seven : ¬ (cycleGraph 7).IsDistanceHereditary :=
  isSquco_cycleGraph_seven.not_isDistanceHereditary

/-- Concrete witness check: `cycleGraph 7` has no simplicial vertices. -/
theorem not_isSimplicial_cycleGraph_seven (x : Fin 7) : ¬ (cycleGraph 7).IsSimplicial x :=
  isSquco_cycleGraph_seven.not_isSimplicial x

/-- Concrete witness check: `cycleGraph 7` has no twin pair. -/
theorem not_hasTwinPair_cycleGraph_seven : ¬ (cycleGraph 7).HasTwinPair := by
  have hsep : ∀ u v : Fin 7, u ≠ v → ∃ w : Fin 7,
      w ≠ u ∧ w ≠ v ∧ ¬ ((cycleGraph 7).Adj u w ↔ (cycleGraph 7).Adj v w) := by
    decide
  rw [hasTwinPair_iff]
  rintro ⟨u, v, huv⟩
  obtain ⟨w, hwu, hwv, hnot⟩ := hsep u v huv.ne
  exact hnot (huv.adj_iff hwu hwv)

end ConcreteWitnesses

end Papers.arxiv_2609_28702
