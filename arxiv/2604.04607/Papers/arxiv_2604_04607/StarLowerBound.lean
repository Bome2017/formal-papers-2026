module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04607.Centers
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bootstrap Percolation of Extension Hypergraphs: Star Lower Bound

Lower bound `M_{F^{(k)}(K_{1, t - 1})}(n) ≥ t - 1` for sufficiently large `n`, showing that the
constant upper bound on the maximum running time cannot be made independent of `|V(G)|`.

## Main declarations

* `Papers.arxiv_2604_04607.star_lower_bound`: for `2 ≤ k` and `1 ≤ t`, there exists `N` such
  that `t - 1 ≤ maxRunningTime (kExtension (SimpleGraph.starGraph (⟨0, ht⟩ : Fin t)) k hk) n`
  for all `N ≤ n` (proved under standard Lean axioms).

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Proposition 1.2 (`prop:not absolute constant lower bound`) and Section 4 (`sec:prop`):
    `star_lower_bound`.

## Formalization Notes

None.
-/

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

/-! ### Star graph edge helpers and bootstrap completion criteria -/

section StarHelpers

private lemma starGraph_edge_mem_zero {m : ℕ} [NeZero m]
    (e : ↥(SimpleGraph.starGraph (0 : Fin m)).edgeFinset) : (0 : Fin m) ∈ e.1 := by
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with | _ a b
  have hadj := (SimpleGraph.starGraph (0 : Fin m)).mem_edgeFinset.mp he'
  rcases (SimpleGraph.starGraph_adj.mp hadj).2 with rfl | rfl <;> simp

private lemma starGraph_edge_eq_of_mem_ne {m : ℕ} [NeZero m]
    {e : ↥(SimpleGraph.starGraph (0 : Fin m)).edgeFinset} {x : Fin m}
    (hx : x ∈ e.1) (hx0 : x ≠ 0) : e.1 = s((0 : Fin m), x) := by
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with | _ a b
  have hadj := (SimpleGraph.starGraph (0 : Fin m)).mem_edgeFinset.mp he'
  rcases (SimpleGraph.starGraph_adj.mp hadj).2 with rfl | rfl
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (hx0 rfl).elim
    · rfl
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Sym2.eq_swap
    · exact (hx0 rfl).elim

private lemma starGraph_edge_mem_of_ne_zero {m : ℕ} [NeZero m] {j : Fin m} (hj : j ≠ 0) :
    s((0 : Fin m), j) ∈ (SimpleGraph.starGraph (0 : Fin m)).edgeFinset :=
  (SimpleGraph.starGraph (0 : Fin m)).mem_edgeFinset.mpr
    (SimpleGraph.starGraph_center_adj hj.symm)

private lemma starGraph_edge_exists_ne_zero {m : ℕ} [NeZero m]
    (eg : ↥(SimpleGraph.starGraph (0 : Fin m)).edgeFinset) :
    ∃ j : Fin m, j ≠ 0 ∧ eg.1 = s((0 : Fin m), j) := by
  obtain ⟨e', he'⟩ := eg
  induction e' using Sym2.ind with | _ a b
  have hadj := (SimpleGraph.starGraph (0 : Fin m)).mem_edgeFinset.mp he'
  rcases SimpleGraph.starGraph_adj.mp hadj with ⟨hne, rfl | rfl⟩
  · exact ⟨b, hne.symm, rfl⟩
  · exact ⟨a, hne, Sym2.eq_swap⟩

private noncomputable def starLeaf {m : ℕ} [NeZero m]
    (eg : ↥(SimpleGraph.starGraph (0 : Fin m)).edgeFinset) : Fin m :=
  (starGraph_edge_exists_ne_zero eg).choose

private lemma starLeaf_ne_zero {m : ℕ} [NeZero m]
    (eg : ↥(SimpleGraph.starGraph (0 : Fin m)).edgeFinset) : starLeaf eg ≠ 0 :=
  (starGraph_edge_exists_ne_zero eg).choose_spec.1

private lemma starLeaf_val_ne_zero {m : ℕ} [NeZero m]
    (eg : ↥(SimpleGraph.starGraph (0 : Fin m)).edgeFinset) : (starLeaf eg).1 ≠ 0 := by
  simpa using Fin.val_ne_of_ne (starLeaf_ne_zero eg)

private lemma starGraph_edge_eq_starLeaf {m : ℕ} [NeZero m]
    (eg : ↥(SimpleGraph.starGraph (0 : Fin m)).edgeFinset) :
    eg.1 = s((0 : Fin m), starLeaf eg) :=
  (starGraph_edge_exists_ne_zero eg).choose_spec.2

private lemma starLeaf_injective {m : ℕ} [NeZero m] :
    Function.Injective (starLeaf (m := m)) := fun eg₁ eg₂ h ↦ by
  apply Subtype.ext
  rw [starGraph_edge_eq_starLeaf eg₁, starGraph_edge_eq_starLeaf eg₂, h]

private lemma starGraph_edge_fin2_eq (eg : ↥(SimpleGraph.starGraph (0 : Fin 2)).edgeFinset) :
    eg = ⟨s((0 : Fin 2), 1), starGraph_edge_mem_of_ne_zero (by decide)⟩ := by
  apply Subtype.ext
  rw [starGraph_edge_eq_starLeaf eg]
  have hj : starLeaf eg = 1 := by
    have h0 := starLeaf_ne_zero eg
    omega
  rw [hj]

private lemma markedCopyOfCenter_edgeImage {U V : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V) (hy_card : ∀ e, #(y e) = k - 2)
    (hy_disj_center : ∀ e, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e, e.1.toFinset.image π ∪ y e ∈ H.edges) (eg : ↥G.edgeFinset) :
    (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).edgeImage eg =
      eg.1.toFinset.image π ∪ y eg := by
  classical
  let F := markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro v hv
    rcases (F.mem_edgeImage_iff eg).mp hv with ⟨z, hz, rfl⟩
    rcases z with u | ⟨eg', i⟩
    · have hu : u ∈ eg.1 := (mem_extEdge_left_iff G k).mp hz
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Sym2.mem_toFinset.mpr hu, ?_⟩)
      exact markedCopyOfCenter_centerVertex hk π hπ y hy_card hy_disj_center hy_disj hy_edges u
    · have heg' : eg' = eg := (mem_extEdge_right_iff G k).mp hz
      subst heg'
      refine Finset.mem_union_right _ ?_
      exact markedCopyOfCenter_extVertex_mem hk π hπ y hy_card hy_disj_center hy_disj
        hy_edges eg' i
  · have hdisj : Disjoint (eg.1.toFinset.image π) (y eg) := by
      refine (hy_disj_center eg).symm.mono_left ?_
      exact Finset.image_subset_image (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hπ,
      Sym2.card_toFinset_of_not_isDiag eg.1
        (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp eg.2)),
      hy_card eg, F.card_edgeImage eg]
    omega

private lemma mem_bootstrapStep_of_star_completion
    {V : Type*} [Fintype V] [DecidableEq V]
    {k t : ℕ} [NeZero t] (hk : 2 ≤ k) (H : UniformHypergraph k V)
    {e : Finset V} (he : #e = k)
    (π : Fin t → V) (hπ : Function.Injective π)
    (y : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset → Finset V)
    (hy_card : ∀ eg, #(y eg) = k - 2)
    (hy_disj_center : ∀ eg, Disjoint (y eg) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set _).PairwiseDisjoint y)
    (eg₀ : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset)
    (heg₀ : eg₀.1.toFinset.image π ∪ y eg₀ = e)
    (hy_edges : ∀ eg, eg ≠ eg₀ → eg.1.toFinset.image π ∪ y eg ∈ H.edges) :
    e ∈ (bootstrapStep (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk) H).edges := by
  by_cases heH : e ∈ H.edges
  · exact edges_subset_bootstrapStep _ _ heH
  · have hy_ins : ∀ eg, eg.1.toFinset.image π ∪ y eg ∈ (insertEdge H he).edges := fun eg ↦ by
      rw [mem_insertEdge_edges_iff]
      by_cases h : eg = eg₀
      · left; rw [h, heg₀]
      · right; exact hy_edges eg h
    let M := markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_ins
    have heM : e ∈ M.sub.edges := by
      have hsub := M.edgeImage_mem_sub_edges eg₀
      rwa [markedCopyOfCenter_edgeImage hk π hπ y hy_card hy_disj_center hy_disj hy_ins,
        heg₀] at hsub
    exact (mem_bootstrapStep_edges_iff_subhypergraph _ H).mpr
      (Or.inr ⟨heH, he, M.sub, heM, UniformHypergraph.isIso_iff.mpr ⟨M.iso⟩⟩)

private lemma exists_center_flower_of_mem_bootstrapStep_sdiff
    {V : Type*} [Fintype V] [DecidableEq V]
    {k t : ℕ} [NeZero t] (hk : 2 ≤ k) (H : UniformHypergraph k V) {e : Finset V}
    (he_step : e ∈ (bootstrapStep (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk) H).edges)
    (he_not : e ∉ H.edges) :
    ∃ u ∈ e, ∃ E : Finset (Finset V),
      E ⊆ H.edges ∧ t - 2 ≤ #E ∧ (∀ f ∈ E, u ∈ f) ∧
        (E : Set (Finset V)).PairwiseDisjoint (fun f ↦ f.erase u) := by
  classical
  rcases (mem_bootstrapStep_edges_iff_subhypergraph _ H).mp he_step with
    heH | ⟨_, he_card, S, heS, hIso⟩
  · exact (he_not heH).elim
  obtain ⟨iso⟩ := UniformHypergraph.isIso_iff.mp hIso
  let M : MarkedCopy (SimpleGraph.starGraph (0 : Fin t)) k hk (insertEdge H he_card) := ⟨S, iso⟩
  obtain ⟨eg₀, heg₀⟩ := M.exists_edgeImage_eq_of_mem_sub_edges heS
  let u := M.centerVertex (0 : Fin t)
  have hu_e : u ∈ e := by
    rw [← heg₀, M.centerVertex_mem_edgeImage_iff]
    exact starGraph_edge_mem_zero eg₀
  have hdisj_edges : ∀ ⦃eg₁ eg₂ : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset⦄,
      eg₁ ≠ eg₂ → Disjoint ((M.edgeImage eg₁).erase u) ((M.edgeImage eg₂).erase u) := by
    intro eg₁ eg₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hv₁' := Finset.mem_erase.mp hv₁
    have hv₂' := Finset.mem_erase.mp hv₂
    rcases (M.mem_edgeImage_iff eg₁).mp hv₁'.2 with ⟨z₁, hz₁, rfl⟩
    rcases (M.mem_edgeImage_iff eg₂).mp hv₂'.2 with ⟨z₂, hz₂, hzEq⟩
    have hz : z₁ = z₂ := M.iso.injective (Subtype.ext hzEq.symm)
    subst hz
    rcases z₁ with x | ⟨eg', i⟩
    · have hx₁ : x ∈ eg₁.1 := (mem_extEdge_left_iff _ k).mp hz₁
      have hx₂ : x ∈ eg₂.1 := (mem_extEdge_left_iff _ k).mp hz₂
      have hx0 : x ≠ 0 := fun hx0 ↦ hv₁'.1 (by subst hx0; rfl)
      apply hne
      apply Subtype.ext
      rw [starGraph_edge_eq_of_mem_ne hx₁ hx0, starGraph_edge_eq_of_mem_ne hx₂ hx0]
    · have h1 : eg' = eg₁ := (mem_extEdge_right_iff _ k).mp hz₁
      have h2 : eg' = eg₂ := (mem_extEdge_right_iff _ k).mp hz₂
      exact hne (h1.symm.trans h2)
  have hinj_img : Function.Injective M.edgeImage := fun eg₁ eg₂ hEq ↦ by
    by_contra hne
    have hdisj := hdisj_edges hne
    rw [hEq] at hdisj
    have hcard : 1 ≤ #((M.edgeImage eg₂).erase u) := by
      have hk2 := M.card_edgeImage eg₂
      by_cases hu : u ∈ M.edgeImage eg₂
      · rw [Finset.card_erase_of_mem hu, hk2]; omega
      · rw [Finset.erase_eq_of_notMem hu, hk2]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
    exact Finset.disjoint_left.mp hdisj hv hv
  let j₀ := starLeaf eg₀
  let J : Finset (Fin t) := (Finset.univ.erase 0).erase j₀
  have hj₀_mem : j₀ ∈ Finset.univ.erase (0 : Fin t) :=
    Finset.mem_erase.mpr ⟨starLeaf_ne_zero eg₀, Finset.mem_univ _⟩
  have h0_mem : (0 : Fin t) ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
  have hJ_card : #J = t - 2 := by
    rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem h0_mem,
      Finset.card_univ, Fintype.card_fin]
    omega
  let E : Finset (Finset V) :=
    J.attach.image fun j ↦
      M.edgeImage ⟨s(0, j.1), starGraph_edge_mem_of_ne_zero
        (Finset.mem_erase.mp (Finset.mem_erase.mp j.2).2).1⟩
  have hE_inj : Set.InjOn
      (fun j : ↥J ↦ M.edgeImage ⟨s(0, j.1), starGraph_edge_mem_of_ne_zero
        (Finset.mem_erase.mp (Finset.mem_erase.mp j.2).2).1⟩) J.attach := by
    intro a _ b _ hEq
    have h1 := Subtype.mk.inj (hinj_img hEq)
    have ha0 : a.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp a.2).2).1
    have hmem : a.1 ∈ s((0 : Fin t), b.1) := by rw [← h1]; simp
    rcases Sym2.mem_iff.mp hmem with h0 | hab
    · exact (ha0 h0).elim
    · exact Subtype.ext hab
  refine ⟨u, hu_e, E, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
    let eg : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset :=
      ⟨s(0, j.1), starGraph_edge_mem_of_ne_zero
        (Finset.mem_erase.mp (Finset.mem_erase.mp j.2).2).1⟩
    have heg_mem := M.edgeImage_mem_edges eg
    rw [mem_insertEdge_edges_iff] at heg_mem
    refine heg_mem.resolve_left fun hEq ↦ ?_
    have heg_eq := hinj_img (hEq.trans heg₀.symm)
    have hj_ne : j.1 ≠ j₀ := (Finset.mem_erase.mp j.2).1
    have h1 : s((0 : Fin t), j.1) = s((0 : Fin t), j₀) := by
      have h0 := congrArg Subtype.val heg_eq
      rwa [← starGraph_edge_eq_starLeaf eg₀]
    have hmem : j.1 ∈ s((0 : Fin t), j₀) := by rw [← h1]; simp
    rcases Sym2.mem_iff.mp hmem with h0 | hab
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp j.2).2).1 h0
    · exact hj_ne hab
  · rw [Finset.card_image_of_injOn hE_inj, Finset.card_attach, hJ_card]
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
    rw [M.centerVertex_mem_edgeImage_iff]
    exact starGraph_edge_mem_zero _
  · intro f₁ hf₁ f₂ hf₂ hne
    rcases Finset.mem_image.mp hf₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hf₂ with ⟨j₂, _, rfl⟩
    refine hdisj_edges fun hEq ↦ hne (congrArg M.edgeImage hEq)

end StarHelpers

/-! ### Small star case `t = 2` -/

section SmallCases

private lemma star_lower_bound_two {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    1 ≤ maxRunningTime (kExtension (SimpleGraph.starGraph (0 : Fin 2)) k hk) n := by
  let F := kExtension (SimpleGraph.starGraph (0 : Fin 2)) k hk
  let H₀ := UniformHypergraph.empty k (Fin n)
  have huniv : k ≤ #(Finset.univ : Finset (Fin n)) := by simpa using hn
  obtain ⟨e, _, he_card⟩ := Finset.exists_subset_card_eq huniv
  have he_pos : 0 < #e := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp he_pos
  have ha_card : #(e.erase a) = k - 1 := by rw [Finset.card_erase_of_mem ha, he_card]
  have ha_pos : 0 < #(e.erase a) := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp ha_pos
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbe : b ∈ e := (Finset.mem_erase.mp hb).2
  let π : Fin 2 → Fin n := fun i ↦ if i = 0 then a else b
  have hπ : Function.Injective π := fun i j h ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · have h' : a = b := by simpa [π] using h
      exact (hba h'.symm).elim
    · have h' : b = a := by simpa [π] using h
      exact (hba h').elim
    · rfl
  let u : Finset (Fin n) := (e.erase a).erase b
  have hu_card : #u = k - 2 := by
    rw [Finset.card_erase_of_mem hb, ha_card]; omega
  let eg₀ : ↥(SimpleGraph.starGraph (0 : Fin 2)).edgeFinset :=
    ⟨s(0, 1), starGraph_edge_mem_of_ne_zero (by decide)⟩
  let y : ↥(SimpleGraph.starGraph (0 : Fin 2)).edgeFinset → Finset (Fin n) := fun _ ↦ u
  have hy_disj_center : ∀ eg, Disjoint (y eg) (Finset.univ.image π) := fun _ ↦ by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
    fin_cases i
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 rfl
    · exact (Finset.mem_erase.mp hx).1 rfl
  have hy_disj : (Set.univ : Set ↥(SimpleGraph.starGraph (0 : Fin 2)).edgeFinset).PairwiseDisjoint
      y := fun eg₁ _ eg₂ _ hne ↦
    (hne ((starGraph_edge_fin2_eq eg₁).trans (starGraph_edge_fin2_eq eg₂).symm)).elim
  have heg₀ : eg₀.1.toFinset.image π ∪ y eg₀ = e := by
    ext x
    simp only [eg₀, y, u, Finset.mem_union, Finset.mem_image, Sym2.mem_toFinset,
      Finset.mem_erase, Sym2.mem_iff]
    constructor
    · rintro (⟨i, rfl | rfl, rfl⟩ | ⟨hxb, hxa, hxe⟩)
      · simpa [π] using ha
      · simpa [π] using hbe
      · exact hxe
    · intro hxe
      by_cases hxa : x = a
      · left; exact ⟨0, Or.inl rfl, by simp [π, hxa]⟩
      · by_cases hxb : x = b
        · left; exact ⟨1, Or.inr rfl, by simp [π, hxb]⟩
        · right; exact ⟨hxb, hxa, hxe⟩
  have he_step : e ∈ (bootstrapStep F H₀).edges := by
    refine mem_bootstrapStep_of_star_completion hk H₀ he_card π hπ y (fun _ ↦ hu_card)
      hy_disj_center hy_disj eg₀ heg₀ (fun eg hne ↦ ?_)
    exact (hne (starGraph_edge_fin2_eq eg)).elim
  have hne : H₀.edges ≠ (bootstrapStep F H₀).edges := fun hEq ↦ by
    have hmem : e ∈ H₀.edges := hEq ▸ he_step
    rw [UniformHypergraph.edges_empty] at hmem
    exact Finset.notMem_empty e hmem
  have hpos : 0 < runningTime F H₀ := by
    by_contra h0
    have heq := bootstrapProcess_eq_of_runningTime_le F H₀ (m := 0) (by omega)
    exact hne (congrArg UniformHypergraph.edges heq)
  exact hpos.trans_le (le_maxRunningTime F H₀)

end SmallCases

/-! ### General construction for `3 ≤ t` -/

section GeneralConstruction

private abbrev StarExt (h k : ℕ) : Type :=
  ExtVertex (SimpleGraph.starGraph (0 : Fin (h + 2))) k

private abbrev StarLowerVertex (k t wSize : ℕ) : Type :=
  (Σ h : Fin (t - 2), StarExt h.1 k) ⊕ Fin wSize

private def starLowerBaseCard (k t : ℕ) : ℕ :=
  ∑ h : Fin (t - 2), Fintype.card (StarExt h.1 k)

private lemma card_starLowerVertex (k t wSize : ℕ) :
    Fintype.card (StarLowerVertex k t wSize) = starLowerBaseCard k t + wSize := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rfl

private def starLowerCenter {k t wSize : ℕ} (h : Fin (t - 2)) :
    StarLowerVertex k t wSize :=
  Sum.inl ⟨h, Sum.inl (0 : Fin (h.1 + 2))⟩

private lemma starLowerCenter_injective {k t wSize : ℕ} :
    Function.Injective (starLowerCenter (k := k) (t := t) (wSize := wSize)) := fun _ _ h ↦ by
  cases h; rfl

private def starLowerW (k t wSize : ℕ) : Finset (StarLowerVertex k t wSize) :=
  Finset.univ.image Sum.inr

private lemma card_starLowerW (k t wSize : ℕ) :
    #(starLowerW k t wSize) = wSize := by
  rw [starLowerW, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_fin]

private lemma mem_starLowerW_iff {k t wSize : ℕ} {x : StarLowerVertex k t wSize} :
    x ∈ starLowerW k t wSize ↔ ∃ w : Fin wSize, Sum.inr w = x := by
  simp [starLowerW]

private lemma starLowerCenter_notMem_W {k t wSize : ℕ} (h : Fin (t - 2)) :
    starLowerCenter h ∉ starLowerW k t wSize := by
  rw [mem_starLowerW_iff]
  rintro ⟨_, hw⟩
  cases hw

private def starLowerEmbed {k t wSize : ℕ} (h : Fin (t - 2)) :
    StarExt h.1 k ↪ StarLowerVertex k t wSize :=
  ⟨fun z ↦ Sum.inl ⟨h, z⟩, fun _ _ hEq ↦ by cases hEq; rfl⟩

private noncomputable def starLowerH0 {k t : ℕ} (hk : 2 ≤ k) (wSize : ℕ) :
    UniformHypergraph k (StarLowerVertex k t wSize) where
  edges := by
    classical
    exact Finset.univ.biUnion fun h : Fin (t - 2) ↦
      (kExtension (SimpleGraph.starGraph (0 : Fin (h.1 + 2))) k hk).edges.map
        (Finset.mapEmbedding (starLowerEmbed h)).toEmbedding
  edge_card f hf := by
    classical
    rcases Finset.mem_biUnion.mp hf with ⟨h, _, hf_map⟩
    rcases Finset.mem_map.mp hf_map with ⟨g, hg, rfl⟩
    simpa using (kExtension (SimpleGraph.starGraph (0 : Fin (h.1 + 2))) k hk).edge_card g hg

private lemma mem_starLowerH0_edges_iff {k t wSize : ℕ} (hk : 2 ≤ k)
    {f : Finset (StarLowerVertex k t wSize)} :
    f ∈ (starLowerH0 hk wSize).edges ↔
      ∃ (h : Fin (t - 2)) (eg : ↥(SimpleGraph.starGraph (0 : Fin (h.1 + 2))).edgeFinset),
        (extEdge (SimpleGraph.starGraph (0 : Fin (h.1 + 2))) k eg).map
          (starLowerEmbed h) = f := by
  classical
  simp only [starLowerH0, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, mem_kExtension_edges_iff]
  constructor
  · rintro ⟨h, g, ⟨eg, rfl⟩, rfl⟩
    exact ⟨h, eg, rfl⟩
  · rintro ⟨h, eg, rfl⟩
    exact ⟨h, extEdge _ k eg, ⟨eg, rfl⟩, rfl⟩

private lemma starLowerH0_edge_disjoint_W {k t wSize : ℕ} (hk : 2 ≤ k)
    {f : Finset (StarLowerVertex k t wSize)} (hf : f ∈ (starLowerH0 hk wSize).edges) :
    Disjoint f (starLowerW k t wSize) := by
  rw [Finset.disjoint_left]
  intro x hxf hxW
  rcases (mem_starLowerH0_edges_iff hk).mp hf with ⟨h, eg, rfl⟩
  rcases Finset.mem_map.mp hxf with ⟨z, _, rfl⟩
  rcases mem_starLowerW_iff.mp hxW with ⟨w, hw⟩
  cases hw

private lemma starLowerH0_edge_eq_of_mem {k t wSize : ℕ} (hk : 2 ≤ k)
    {u : StarLowerVertex k t wSize} (hu_not : ∀ h : Fin (t - 2), u ≠ starLowerCenter h)
    {f₁ f₂ : Finset (StarLowerVertex k t wSize)}
    (hf₁ : f₁ ∈ (starLowerH0 hk wSize).edges) (hf₂ : f₂ ∈ (starLowerH0 hk wSize).edges)
    (hu₁ : u ∈ f₁) (hu₂ : u ∈ f₂) : f₁ = f₂ := by
  rcases (mem_starLowerH0_edges_iff hk).mp hf₁ with ⟨h₁, eg₁, rfl⟩
  rcases (mem_starLowerH0_edges_iff hk).mp hf₂ with ⟨h₂, eg₂, rfl⟩
  rcases Finset.mem_map.mp hu₁ with ⟨z₁, hz₁, rfl⟩
  rcases Finset.mem_map.mp hu₂ with ⟨z₂, hz₂, hEq⟩
  have hh : h₁ = h₂ := by cases hEq; rfl
  subst hh
  have hz : z₁ = z₂ := (starLowerEmbed h₁).injective hEq.symm
  subst hz
  rcases z₁ with a | ⟨eg', i⟩
  · have ha0 : a ≠ 0 := fun ha0 ↦ by subst ha0; exact hu_not h₁ rfl
    have ha₁ : a ∈ eg₁.1 := (mem_extEdge_left_iff _ k).mp hz₁
    have ha₂ : a ∈ eg₂.1 := (mem_extEdge_left_iff _ k).mp hz₂
    have heg : eg₁ = eg₂ := Subtype.ext
      ((starGraph_edge_eq_of_mem_ne ha₁ ha0).trans (starGraph_edge_eq_of_mem_ne ha₂ ha0).symm)
    rw [heg]
  · have heg₁ : eg' = eg₁ := (mem_extEdge_right_iff _ k).mp hz₁
    have heg₂ : eg' = eg₂ := (mem_extEdge_right_iff _ k).mp hz₂
    rw [← heg₁, ← heg₂]

private lemma starLowerH0_card_incEdges_center {k t wSize : ℕ} (hk : 2 ≤ k) (h : Fin (t - 2))
    {E : Finset (Finset (StarLowerVertex k t wSize))}
    (hE : E ⊆ (starLowerH0 hk wSize).edges) (hc : ∀ f ∈ E, starLowerCenter h ∈ f) :
    #E ≤ h.1 + 1 := by
  classical
  let A : Finset (Fin (h.1 + 2)) := Finset.univ.erase 0
  let φ : ↥A → Finset (StarLowerVertex k t wSize) := fun a ↦
    (extEdge (SimpleGraph.starGraph (0 : Fin (h.1 + 2))) k
      ⟨s(0, a.1), starGraph_edge_mem_of_ne_zero (Finset.mem_erase.mp a.2).1⟩).map
        (starLowerEmbed h)
  have hsub : E ⊆ A.attach.image φ := by
    intro f hf
    rcases (mem_starLowerH0_edges_iff hk).mp (hE hf) with ⟨h', eg, rfl⟩
    rcases Finset.mem_map.mp (hc _ hf) with ⟨z, _, hzEq⟩
    have hh : h' = h := by
      dsimp only [starLowerEmbed, starLowerCenter] at hzEq
      cases hzEq; rfl
    subst hh
    obtain ⟨a, ha0, ha_eq⟩ := starGraph_edge_exists_ne_zero eg
    have heg : eg = ⟨s(0, a), starGraph_edge_mem_of_ne_zero ha0⟩ := Subtype.ext ha_eq
    rw [heg]
    exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  calc #E
      ≤ #(A.attach.image φ) := Finset.card_le_card hsub
    _ ≤ #A.attach := Finset.card_image_le
    _ = #A := Finset.card_attach
    _ = h.1 + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega

end GeneralConstruction

/-! ### Induction invariants and star-extension steps for `3 ≤ t` -/

section InductionProof

private noncomputable def starProc (k t wSize : ℕ) [NeZero t] (hk : 2 ≤ k) :
    ℕ → UniformHypergraph k (StarLowerVertex k t wSize) :=
  bootstrapProcess (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk) (starLowerH0 hk wSize)

private def Inv1 (k t wSize : ℕ) [NeZero t] (hk : 2 ≤ k) (i : ℕ) : Prop :=
  ∀ e ∈ (starProc k t wSize hk i).edges, e ∉ (starLowerH0 hk wSize).edges →
    ∃ h : Fin (t - 2), t - 2 - i ≤ h.1 ∧ starLowerCenter h ∈ e

private def Inv2 (k t wSize : ℕ) [NeZero t] (hk : 2 ≤ k) (i : ℕ) : Prop :=
  ∀ h : Fin (t - 2), t - 2 - i ≤ h.1 → ∀ ℓ : Fin (t - 2), ℓ ≠ h →
    ∀ w : Finset (StarLowerVertex k t wSize), w ⊆ starLowerW k t wSize → #w = k - 2 →
      insert (starLowerCenter h) (insert (starLowerCenter ℓ) w) ∈
        (starProc k t wSize hk i).edges

private def Inv3 (k t wSize : ℕ) [NeZero t] (hk : 2 ≤ k) (i : ℕ) : Prop :=
  ∀ h : Fin (t - 2), t - 2 - i ≤ h.1 →
    ∀ w : Finset (StarLowerVertex k t wSize), w ⊆ starLowerW k t wSize → #w = k - 1 →
      insert (starLowerCenter h) w ∈ (starProc k t wSize hk i).edges

private lemma inv1_step {k t wSize : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 3 ≤ t) {i : ℕ}
    (hi : i + 1 ≤ t - 3) (h1 : Inv1 k t wSize hk i) : Inv1 k t wSize hk (i + 1) := by
  classical
  intro e he he0
  change e ∈ (bootstrapStep (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk)
    (starProc k t wSize hk i)).edges at he
  by_cases hei : e ∈ (starProc k t wSize hk i).edges
  · obtain ⟨h, hh, hmem⟩ := h1 e hei he0
    exact ⟨h, by omega, hmem⟩
  · obtain ⟨u, hue, E, hE_sub, hE_card, hu_mem, hE_disj⟩ :=
      exists_center_flower_of_mem_bootstrapStep_sdiff hk (starProc k t wSize hk i) he hei
    by_contra hnone
    push Not at hnone
    let E_new := E.filter (· ∉ (starLowerH0 hk wSize).edges)
    let E_old := E.filter (· ∈ (starLowerH0 hk wSize).edges)
    have hE_split : #E ≤ #E_old + #E_new := by
      have hunion : E ⊆ E_old ∪ E_new := fun f hf ↦ by
        by_cases hf0 : f ∈ (starLowerH0 hk wSize).edges
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hf0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hf0⟩)
      exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    have hnew_ex : ∀ f ∈ E_new, ∃ h : Fin (t - 2), t - 2 - i ≤ h.1 ∧ starLowerCenter h ∈ f :=
      fun f hf ↦ h1 f (hE_sub (Finset.mem_filter.mp hf).1) (Finset.mem_filter.mp hf).2
    have hE_new_le : #E_new ≤ i := by
      have hIco_card : #(Finset.Ico (t - 2 - i) (t - 2)) = i := by
        rw [Nat.card_Ico]; omega
      rw [← hIco_card]
      have hex_sub : ∀ f : Finset (StarLowerVertex k t wSize), ∃ h : Fin (t - 2),
          f ∈ E_new → t - 2 - i ≤ h.1 ∧ starLowerCenter h ∈ f := fun f ↦ by
        by_cases hf : f ∈ E_new
        · obtain ⟨h, hh, hmem⟩ := hnew_ex f hf
          exact ⟨h, fun _ ↦ ⟨hh, hmem⟩⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ (hf h).elim⟩
      let pick : Finset (StarLowerVertex k t wSize) → ℕ := fun f ↦ (hex_sub f).choose.1
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro f hf
        exact Finset.mem_Ico.mpr ⟨((hex_sub f).choose_spec hf).1, (hex_sub f).choose.2⟩
      · intro f₁ hf₁ f₂ hf₂ hEq
        by_contra hne
        have hspec₁ := (hex_sub f₁).choose_spec hf₁
        have hspec₂ := (hex_sub f₂).choose_spec hf₂
        have hpick_eq : (hex_sub f₁).choose = (hex_sub f₂).choose := Fin.ext hEq
        have hu_ne : starLowerCenter (hex_sub f₁).choose ≠ u := fun huEq ↦
          hnone (hex_sub f₁).choose (by omega) (huEq ▸ hue)
        have hm₁ : starLowerCenter (hex_sub f₁).choose ∈ f₁.erase u :=
          Finset.mem_erase.mpr ⟨hu_ne, hspec₁.2⟩
        have hm₂ : starLowerCenter (hex_sub f₁).choose ∈ f₂.erase u := by
          refine Finset.mem_erase.mpr ⟨hu_ne, ?_⟩
          rw [hpick_eq]
          exact hspec₂.2
        exact Finset.disjoint_left.mp
          (hE_disj (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hne) hm₁ hm₂
    have hE_old_le : #E_old ≤ t - 3 - i := by
      by_cases huc : ∃ h : Fin (t - 2), u = starLowerCenter h
      · rcases huc with ⟨h, rfl⟩
        have hh_lt : h.1 < t - 2 - (i + 1) := by
          by_contra hge
          exact hnone h (by omega) hue
        have hsub : E_old ⊆ (starLowerH0 hk wSize).edges := fun _ hf ↦
          (Finset.mem_filter.mp hf).2
        have hinc : ∀ f ∈ E_old, starLowerCenter h ∈ f := fun f hf ↦
          hu_mem f (Finset.mem_filter.mp hf).1
        exact (starLowerH0_card_incEdges_center hk h hsub hinc).trans (by omega)
      · push Not at huc
        have hcard1 : #E_old ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦
          starLowerH0_edge_eq_of_mem hk huc (Finset.mem_filter.mp hf₁).2
            (Finset.mem_filter.mp hf₂).2 (hu_mem f₁ (Finset.mem_filter.mp hf₁).1)
            (hu_mem f₂ (Finset.mem_filter.mp hf₂).1)
        omega
    omega

private lemma star_extend_step {k t wSize : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 3 ≤ t)
    (hwSize : k + (t - 2) * (k - 2) ≤ wSize) {i : ℕ}
    (h2 : Inv2 k t wSize hk i)
    (h₀ : Fin (t - 2)) (hh₀ : h₀.1 = t - 3 - i)
    (vLast : StarLowerVertex k t wSize) (wLast : Finset (StarLowerVertex k t wSize))
    (hwLast_sub : wLast ⊆ starLowerW k t wSize) (hwLast_card : #wLast = k - 2)
    (hvLast_not : vLast ∉ wLast)
    (hvLast_ne_F : ∀ z : StarExt h₀.1 k, vLast ≠ Sum.inl ⟨h₀, z⟩)
    (hvLast_ne_hi : ∀ h' : Fin (t - 2), h₀.1 < h'.1 → vLast ≠ starLowerCenter h') :
    insert (starLowerCenter h₀) (insert vLast wLast) ∈
      (starProc k t wSize hk (i + 1)).edges := by
  classical
  let π : Fin t → StarLowerVertex k t wSize := fun j ↦
    if _ : j.1 = 0 then starLowerCenter h₀
    else if hj1 : j.1 ≤ h₀.1 + 1 then Sum.inl ⟨h₀, Sum.inl ⟨j.1, by omega⟩⟩
    else if hj2 : j.1 < t - 1 then starLowerCenter ⟨j.1 - 1, by omega⟩
    else vLast
  have hπ_0 : π 0 = starLowerCenter h₀ := by simp [π]
  have hπ_b1 : ∀ {j : Fin t}, j.1 ≠ 0 → j.1 ≤ h₀.1 + 1 →
      ∃ hlt : j.1 < h₀.1 + 2, π j = Sum.inl ⟨h₀, Sum.inl ⟨j.1, hlt⟩⟩ := fun hj0 hj1 ↦
    ⟨by omega, by dsimp only [π]; rw [dite_eq_right hj0, dite_eq_left hj1]⟩
  have hπ_b2 : ∀ {j : Fin t}, ¬ j.1 ≤ h₀.1 + 1 → j.1 < t - 1 →
      ∃ hlt : j.1 - 1 < t - 2, π j = starLowerCenter ⟨j.1 - 1, hlt⟩ := fun hj1 hj2 ↦
    ⟨by omega, by
      dsimp only [π]; rw [dite_eq_right (by omega), dite_eq_right hj1, dite_eq_left hj2]⟩
  have hπ_last_of : ∀ {j : Fin t}, j.1 = t - 1 → π j = vLast := fun hj ↦ by
    dsimp only [π]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have hπ_last : π ⟨t - 1, by omega⟩ = vLast := hπ_last_of rfl
  have hπ : Function.Injective π := by
    suffices h : ∀ j₁ j₂ : Fin t, j₁.1 ≤ j₂.1 → π j₁ = π j₂ → j₁ = j₂ from
      fun j₁ j₂ hEq ↦ (le_total j₁.1 j₂.1).elim (fun hle ↦ h j₁ j₂ hle hEq)
        (fun hle ↦ (h j₂ j₁ hle hEq.symm).symm)
    intro j₁ j₂ hle hEq
    by_cases hjeq : j₁.1 = j₂.1
    · exact Fin.ext hjeq
    have hlt : j₁.1 < j₂.1 := lt_of_le_of_ne hle hjeq
    by_cases hj1_0 : j₁.1 = 0
    · have h1 : π j₁ = starLowerCenter h₀ := by dsimp only [π]; rw [dite_eq_left hj1_0]
      by_cases hj2_1 : j₂.1 ≤ h₀.1 + 1
      · obtain ⟨hlt2, h2eq⟩ := hπ_b1 (by omega) hj2_1
        rw [h1, h2eq] at hEq
        have := congrArg Fin.val (Sum.inl.inj (eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj hEq)).2))
        simp only [Fin.val_zero] at this; omega
      · by_cases hj2_2 : j₂.1 < t - 1
        · obtain ⟨hlt2, h2eq⟩ := hπ_b2 hj2_1 hj2_2
          rw [h1, h2eq] at hEq
          have := congrArg Fin.val (Sigma.ext_iff.mp (Sum.inl.inj hEq)).1
          dsimp only at this; omega
        · have hj2_l : j₂.1 = t - 1 := by omega
          rw [h1, hπ_last_of hj2_l] at hEq
          exact (hvLast_ne_F (Sum.inl 0) hEq.symm).elim
    · by_cases hj1_1 : j₁.1 ≤ h₀.1 + 1
      · obtain ⟨hlt1, h1eq⟩ := hπ_b1 hj1_0 hj1_1
        by_cases hj2_1 : j₂.1 ≤ h₀.1 + 1
        · obtain ⟨hlt2, h2eq⟩ := hπ_b1 (by omega) hj2_1
          rw [h1eq, h2eq] at hEq
          have := congrArg Fin.val
            (Sum.inl.inj (eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj hEq)).2))
          dsimp only at this; omega
        · by_cases hj2_2 : j₂.1 < t - 1
          · obtain ⟨hlt2, h2eq⟩ := hπ_b2 hj2_1 hj2_2
            rw [h1eq, h2eq] at hEq
            have := congrArg Fin.val (Sigma.ext_iff.mp (Sum.inl.inj hEq)).1
            dsimp only at this; omega
          · have hj2_l : j₂.1 = t - 1 := by omega
            rw [h1eq, hπ_last_of hj2_l] at hEq
            exact (hvLast_ne_F (Sum.inl ⟨j₁.1, hlt1⟩) hEq.symm).elim
      · have hj2_1 : ¬ j₂.1 ≤ h₀.1 + 1 := by omega
        have hj1_2 : j₁.1 < t - 1 := by omega
        obtain ⟨hlt1, h1eq⟩ := hπ_b2 hj1_1 hj1_2
        by_cases hj2_2 : j₂.1 < t - 1
        · obtain ⟨hlt2, h2eq⟩ := hπ_b2 hj2_1 hj2_2
          rw [h1eq, h2eq] at hEq
          have := congrArg Fin.val (Sigma.ext_iff.mp (Sum.inl.inj hEq)).1
          dsimp only at this; omega
        · have hj2_l : j₂.1 = t - 1 := by omega
          rw [h1eq, hπ_last_of hj2_l] at hEq
          exact (hvLast_ne_hi ⟨j₁.1 - 1, hlt1⟩ (by dsimp only; omega) hEq.symm).elim
  let I : Finset (Fin (t - 2)) := Finset.univ.filter fun h' ↦ h₀.1 < h'.1
  let A : Finset (StarLowerVertex k t wSize) := starLowerW k t wSize \ insert vLast wLast
  have hA_size : ∑ _ ∈ I, (k - 2) ≤ #A := by
    have hI_le : #I ≤ t - 2 := (Finset.card_filter_le _ _).trans (by simp)
    have hsub_le : #(insert vLast wLast) ≤ k - 1 :=
      (Finset.card_insert_le _ _).trans (by rw [hwLast_card]; omega)
    have hA_ge : wSize - (k - 1) ≤ #A := by
      have hle := Finset.card_le_card_sdiff_add_card (s := starLowerW k t wSize)
        (t := insert vLast wLast)
      rw [card_starLowerW] at hle
      change wSize ≤ #A + #(insert vLast wLast) at hle
      omega
    have hsum_eq : ∑ _ ∈ I, (k - 2) = #I * (k - 2) := by simp
    rw [hsum_eq]
    calc #I * (k - 2) ≤ (t - 2) * (k - 2) := Nat.mul_le_mul_right _ hI_le
      _ ≤ wSize - (k - 1) := by omega
      _ ≤ #A := hA_ge
  obtain ⟨u, hu_mem, hu_disj⟩ := exists_pairwiseDisjoint_finsets A I (fun _ ↦ k - 2) hA_size
  let egH0 : ∀ j : Fin t, j.1 ≠ 0 → j.1 ≤ h₀.1 + 1 →
      ↥(SimpleGraph.starGraph (0 : Fin (h₀.1 + 2))).edgeFinset := fun j hj0 hj1 ↦
    ⟨s(0, ⟨j.1, by omega⟩), starGraph_edge_mem_of_ne_zero (by
      intro h; apply hj0; exact congrArg Fin.val h)⟩
  let y : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset →
      Finset (StarLowerVertex k t wSize) := fun eg ↦
    let j := starLeaf eg
    if hj1 : j.1 ≤ h₀.1 + 1 then
      (Finset.univ : Finset (Fin (k - 2))).map
        ⟨fun m ↦ starLowerEmbed h₀ (Sum.inr
          (egH0 j (starLeaf_val_ne_zero eg) hj1, m)),
          fun _ _ hEq ↦ (Prod.ext_iff.mp (Sum.inr.inj ((starLowerEmbed h₀).injective hEq))).2⟩
    else if hj2 : j.1 < t - 1 then u ⟨j.1 - 1, by omega⟩
    else wLast
  have hu_mem_branch : ∀ {eg : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset}
      (hj1 : ¬ (starLeaf eg).1 ≤ h₀.1 + 1) (hj2 : (starLeaf eg).1 < t - 1),
      ∃ hlt : (starLeaf eg).1 - 1 < t - 2,
        ⟨(starLeaf eg).1 - 1, hlt⟩ ∈ I ∧
          u ⟨(starLeaf eg).1 - 1, hlt⟩ ⊆ A ∧ #(u ⟨(starLeaf eg).1 - 1, hlt⟩) = k - 2 := by
    intro eg hj1 hj2
    have hlt : (starLeaf eg).1 - 1 < t - 2 := by omega
    have hmemI : (⟨(starLeaf eg).1 - 1, hlt⟩ : Fin (t - 2)) ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change h₀.1 < (starLeaf eg).1 - 1
      omega
    exact ⟨hlt, hmemI, hu_mem _ hmemI⟩
  have hy_b1 : ∀ {eg : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset}
      (hj1 : (starLeaf eg).1 ≤ h₀.1 + 1),
      y eg = (Finset.univ : Finset (Fin (k - 2))).map
        ⟨fun m ↦ starLowerEmbed h₀ (Sum.inr
          (egH0 (starLeaf eg) (starLeaf_val_ne_zero eg) hj1, m)),
          fun _ _ hEq ↦ (Prod.ext_iff.mp (Sum.inr.inj ((starLowerEmbed h₀).injective hEq))).2⟩ :=
    fun hj1 ↦ by dsimp only [y]; rw [dite_eq_left hj1]
  have hy_b2 : ∀ {eg : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset}
      (hj1 : ¬ (starLeaf eg).1 ≤ h₀.1 + 1) (hj2 : (starLeaf eg).1 < t - 1),
      ∃ hlt : (starLeaf eg).1 - 1 < t - 2,
        y eg = u ⟨(starLeaf eg).1 - 1, hlt⟩ := fun hj1 hj2 ↦
    ⟨by omega, by dsimp only [y]; rw [dite_eq_right hj1, dite_eq_left hj2]⟩
  have hy_b3 : ∀ {eg : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset},
      (starLeaf eg).1 = t - 1 → y eg = wLast := fun hj ↦ by
    dsimp only [y]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hy_card : ∀ eg, #(y eg) = k - 2 := fun eg ↦ by
    by_cases hj1 : (starLeaf eg).1 ≤ h₀.1 + 1
    · rw [hy_b1 hj1]; simp
    · by_cases hj2 : (starLeaf eg).1 < t - 1
      · obtain ⟨hlt, hy2⟩ := hy_b2 hj1 hj2
        rw [hy2]
        exact (hu_mem_branch hj1 hj2).2.2.2
      · rw [hy_b3 (by omega)]; exact hwLast_card
  have hpi_not_W : ∀ j : Fin t, π j ∈ starLowerW k t wSize → j.1 = t - 1 ∧ π j = vLast := by
    intro j hjW
    by_cases h0 : j.1 = 0
    · have : π j = starLowerCenter h₀ := by dsimp only [π]; rw [dite_eq_left h0]
      exact (starLowerCenter_notMem_W h₀ (this ▸ hjW)).elim
    · by_cases h1 : j.1 ≤ h₀.1 + 1
      · obtain ⟨_, h1eq⟩ := hπ_b1 h0 h1
        rw [h1eq] at hjW
        rcases mem_starLowerW_iff.mp hjW with ⟨_, hw⟩; cases hw
      · by_cases h2' : j.1 < t - 1
        · obtain ⟨_, h2eq⟩ := hπ_b2 h1 h2'
          exact (starLowerCenter_notMem_W _ (h2eq ▸ hjW)).elim
        · exact ⟨by omega, hπ_last_of (by omega)⟩
  have hy_disj_center : ∀ eg, Disjoint (y eg) (Finset.univ.image π) := fun eg ↦ by
    rw [Finset.disjoint_left]
    intro x hxy himg
    rcases Finset.mem_image.mp himg with ⟨j', _, rfl⟩
    by_cases hj1 : (starLeaf eg).1 ≤ h₀.1 + 1
    · rw [hy_b1 hj1] at hxy
      rcases Finset.mem_map.mp hxy with ⟨m, _, hm⟩
      dsimp only [starLowerEmbed] at hm
      by_cases h0 : j'.1 = 0
      · have hπj : π j' = starLowerCenter h₀ := by dsimp only [π]; rw [dite_eq_left h0]
        rw [hπj] at hm; cases hm
      · by_cases h1 : j'.1 ≤ h₀.1 + 1
        · obtain ⟨_, h1eq⟩ := hπ_b1 h0 h1
          rw [h1eq] at hm; cases hm
        · by_cases h2' : j'.1 < t - 1
          · obtain ⟨_, h2eq⟩ := hπ_b2 h1 h2'
            rw [h2eq] at hm; cases hm
          · rw [hπ_last_of (by omega)] at hm
            exact hvLast_ne_F (Sum.inr (egH0 (starLeaf eg)
              (starLeaf_val_ne_zero eg) hj1, m)) hm.symm
    · by_cases hj2 : (starLeaf eg).1 < t - 1
      · obtain ⟨hlt, hy2⟩ := hy_b2 hj1 hj2
        rw [hy2] at hxy
        have hxA : π j' ∈ A := (hu_mem_branch hj1 hj2).2.2.1 hxy
        rcases Finset.mem_sdiff.mp hxA with ⟨hxW, hx_not⟩
        obtain ⟨_, hπj⟩ := hpi_not_W j' hxW
        rw [hπj] at hx_not
        exact hx_not (Finset.mem_insert_self _ _)
      · rw [hy_b3 (by omega)] at hxy
        obtain ⟨_, hπj⟩ := hpi_not_W j' (hwLast_sub hxy)
        rw [hπj] at hxy
        exact hvLast_not hxy
  have hy_disj : (Set.univ : Set _).PairwiseDisjoint y := fun eg₁ _ eg₂ _ hne ↦ by
    have hval_ne : (starLeaf eg₁).1 ≠ (starLeaf eg₂).1 := fun h ↦
      hne (starLeaf_injective (Fin.ext h))
    dsimp only [Function.onFun]
    by_cases h11 : (starLeaf eg₁).1 ≤ h₀.1 + 1
    · rw [hy_b1 h11]
      by_cases h21 : (starLeaf eg₂).1 ≤ h₀.1 + 1
      · rw [hy_b1 h21, Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨m₁, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨m₂, _, hEq⟩
        have heg := (Prod.ext_iff.mp (Sum.inr.inj ((starLowerEmbed h₀).injective hEq))).1
        have h0 := congrArg Subtype.val heg
        have hmem : (⟨(starLeaf eg₁).1, by omega⟩ : Fin (h₀.1 + 2)) ∈
            s((0 : Fin (h₀.1 + 2)), ⟨(starLeaf eg₂).1, by omega⟩) := by
          dsimp only [egH0] at h0; rw [h0]; simp
        rcases Sym2.mem_iff.mp hmem with hzero | hsame
        · exact starLeaf_val_ne_zero eg₁ (by simpa using congrArg Fin.val hzero)
        · exact hval_ne (by simpa using congrArg Fin.val hsame)
      · by_cases h22 : (starLeaf eg₂).1 < t - 1
        · obtain ⟨_, hy2⟩ := hy_b2 h21 h22
          rw [hy2, Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₁ with ⟨m₁, _, rfl⟩
          have hxW := (Finset.mem_sdiff.mp ((hu_mem_branch h21 h22).2.2.1 hx₂)).1
          rcases mem_starLowerW_iff.mp hxW with ⟨_, hw⟩; cases hw
        · rw [hy_b3 (by omega), Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₁ with ⟨m₁, _, rfl⟩
          rcases mem_starLowerW_iff.mp (hwLast_sub hx₂) with ⟨_, hw⟩; cases hw
    · by_cases h12 : (starLeaf eg₁).1 < t - 1
      · obtain ⟨_, hy1⟩ := hy_b2 h11 h12
        rw [hy1]
        by_cases h21 : (starLeaf eg₂).1 ≤ h₀.1 + 1
        · rw [hy_b1 h21, Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₂ with ⟨m₂, _, rfl⟩
          have hxW := (Finset.mem_sdiff.mp ((hu_mem_branch h11 h12).2.2.1 hx₁)).1
          rcases mem_starLowerW_iff.mp hxW with ⟨_, hw⟩; cases hw
        · by_cases h22 : (starLeaf eg₂).1 < t - 1
          · obtain ⟨_, hy2⟩ := hy_b2 h21 h22
            rw [hy2]
            refine hu_disj (hu_mem_branch h11 h12).2.1 (hu_mem_branch h21 h22).2.1 ?_
            intro hEq
            have h1 : (starLeaf eg₁).1 - 1 = (starLeaf eg₂).1 - 1 := congrArg Fin.val hEq
            exact hval_ne (by omega)
          · rw [hy_b3 (by omega), Finset.disjoint_left]
            intro x hx₁ hx₂
            have hx_not := (Finset.mem_sdiff.mp ((hu_mem_branch h11 h12).2.2.1 hx₁)).2
            exact hx_not (Finset.mem_insert_of_mem hx₂)
      · rw [hy_b3 (by omega)]
        by_cases h21 : (starLeaf eg₂).1 ≤ h₀.1 + 1
        · rw [hy_b1 h21, Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₂ with ⟨m₂, _, rfl⟩
          rcases mem_starLowerW_iff.mp (hwLast_sub hx₁) with ⟨_, hw⟩; cases hw
        · by_cases h22 : (starLeaf eg₂).1 < t - 1
          · obtain ⟨_, hy2⟩ := hy_b2 h21 h22
            rw [hy2, Finset.disjoint_left]
            intro x hx₁ hx₂
            have hx_not := (Finset.mem_sdiff.mp ((hu_mem_branch h21 h22).2.2.1 hx₂)).2
            exact hx_not (Finset.mem_insert_of_mem hx₁)
          · exfalso; omega
  let eg₀ : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset :=
    ⟨s(0, ⟨t - 1, by omega⟩), starGraph_edge_mem_of_ne_zero (by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)⟩
  have hleaf_eg₀ : (starLeaf eg₀).1 = t - 1 := by
    have hmem : starLeaf eg₀ ∈ eg₀.1 := by
      rw [starGraph_edge_eq_starLeaf eg₀]; simp
    have hmem' : starLeaf eg₀ ∈ s((0 : Fin t), ⟨t - 1, by omega⟩) := hmem
    rcases Sym2.mem_iff.mp hmem' with h0 | h1
    · exact (starLeaf_ne_zero eg₀ h0).elim
    · exact congrArg Fin.val h1
  have heg₀ : eg₀.1.toFinset.image π ∪ y eg₀ =
      insert (starLowerCenter h₀) (insert vLast wLast) := by
    rw [hy_b3 hleaf_eg₀]
    ext x
    simp only [eg₀, Finset.mem_union, Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff,
      Finset.mem_insert]
    constructor
    · rintro (⟨j, rfl | rfl, rfl⟩ | hxw)
      · left; exact hπ_0
      · right; left; exact hπ_last
      · right; right; exact hxw
    · rintro (rfl | rfl | hxw)
      · left; exact ⟨0, Or.inl rfl, hπ_0⟩
      · left; exact ⟨⟨t - 1, by omega⟩, Or.inr rfl, hπ_last⟩
      · right; exact hxw
  have hcard_target : #(insert (starLowerCenter h₀) (insert vLast wLast)) = k := by
    have hv_ne : starLowerCenter h₀ ≠ vLast := fun h ↦ hvLast_ne_F (Sum.inl 0) h.symm
    have hc_not : starLowerCenter h₀ ∉ insert vLast wLast := fun hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hw
      · exact hv_ne rfl
      · exact starLowerCenter_notMem_W h₀ (hwLast_sub hw)
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem hvLast_not, hwLast_card]
    omega
  change _ ∈ (bootstrapStep (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk)
    (starProc k t wSize hk i)).edges
  refine mem_bootstrapStep_of_star_completion hk (starProc k t wSize hk i) hcard_target π hπ y
    hy_card hy_disj_center hy_disj eg₀ heg₀ fun eg hne ↦ ?_
  have hj_ne : (starLeaf eg).1 ≠ t - 1 := fun h ↦ by
    apply hne
    apply starLeaf_injective
    exact Fin.ext (h.trans hleaf_eg₀.symm)
  have hj0 : (starLeaf eg).1 ≠ 0 := starLeaf_val_ne_zero eg
  have hpair : eg.1.toFinset.image π = {π 0, π (starLeaf eg)} := by
    rw [starGraph_edge_eq_starLeaf eg]
    ext x
    simp only [Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ha.elim (fun h0 ↦ Or.inl (h0 ▸ hax.symm))
      (fun h1 ↦ Or.inr (h1 ▸ hax.symm)),
      fun h ↦ h.elim (fun h0 ↦ ⟨0, Or.inl rfl, h0.symm⟩)
        (fun h1 ↦ ⟨starLeaf eg, Or.inr rfl, h1.symm⟩)⟩
  by_cases hj1 : (starLeaf eg).1 ≤ h₀.1 + 1
  · rw [hy_b1 hj1]
    have hmem0 : eg.1.toFinset.image π ∪ (Finset.univ : Finset (Fin (k - 2))).map
        ⟨fun m ↦ starLowerEmbed h₀ (Sum.inr
          (egH0 (starLeaf eg) (starLeaf_val_ne_zero eg) hj1, m)),
          fun _ _ hEq ↦ (Prod.ext_iff.mp (Sum.inr.inj ((starLowerEmbed h₀).injective hEq))).2⟩ ∈
        (starLowerH0 hk wSize).edges := by
      refine (mem_starLowerH0_edges_iff hk).mpr ⟨h₀, egH0 (starLeaf eg) hj0 hj1, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_union, Finset.mem_univ, true_and]
      rw [hpair, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨_, hπleaf⟩ := hπ_b1 hj0 hj1
      rw [hπ_0, hπleaf]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases z with a | ⟨eg', m⟩
        · have ha : a ∈ s((0 : Fin (h₀.1 + 2)), ⟨(starLeaf eg).1, by omega⟩) :=
            (mem_extEdge_left_iff _ k).mp hz
          rcases Sym2.mem_iff.mp ha with rfl | rfl
          · left; left; rfl
          · left; right; rfl
        · have heg' : eg' = egH0 (starLeaf eg) hj0 hj1 := (mem_extEdge_right_iff _ k).mp hz
          subst heg'
          right; exact ⟨m, rfl⟩
      · rintro ((rfl | rfl) | ⟨m, rfl⟩)
        · exact ⟨Sum.inl 0, (mem_extEdge_left_iff _ k).mpr (by simp [egH0]), rfl⟩
        · exact ⟨Sum.inl ⟨(starLeaf eg).1, by omega⟩,
            (mem_extEdge_left_iff _ k).mpr (by simp [egH0]), rfl⟩
        · exact ⟨Sum.inr (egH0 (starLeaf eg) hj0 hj1, m),
            (mem_extEdge_right_iff _ k).mpr rfl, rfl⟩
    exact bootstrapProcess_edges_mono _ _ (Nat.zero_le i) hmem0
  · have hj2 : (starLeaf eg).1 < t - 1 := by omega
    obtain ⟨hlt, hmemI, hu_sub, hu_card⟩ := hu_mem_branch hj1 hj2
    obtain ⟨_, hy2⟩ := hy_b2 hj1 hj2
    let h' : Fin (t - 2) := ⟨(starLeaf eg).1 - 1, hlt⟩
    obtain ⟨_, hπleaf⟩ := hπ_b2 hj1 hj2
    rw [hy2, hpair, hπ_0, hπleaf]
    have hset : ({starLowerCenter h₀, starLowerCenter h'} : Finset _) ∪ u h' =
        insert (starLowerCenter h') (insert (starLowerCenter h₀) (u h')) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    have hhh' : t - 2 - i ≤ h'.1 := by
      change t - 2 - i ≤ (starLeaf eg).1 - 1
      omega
    have hne_h' : h₀ ≠ h' := fun hEq ↦ by
      have := congrArg Fin.val hEq
      dsimp only [h'] at this; omega
    exact h2 h' hhh' h₀ hne_h' (u h') (hu_sub.trans Finset.sdiff_subset) hu_card

private lemma inv2_inv3_step {k t wSize : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 3 ≤ t)
    (hwSize : k + (t - 2) * (k - 2) ≤ wSize) {i : ℕ}
    (h2 : Inv2 k t wSize hk i) (h3 : Inv3 k t wSize hk i) :
    Inv2 k t wSize hk (i + 1) ∧ Inv3 k t wSize hk (i + 1) := by
  have hmono : (starProc k t wSize hk i).edges ⊆ (starProc k t wSize hk (i + 1)).edges :=
    edges_subset_bootstrapStep _ _
  constructor
  · intro h hh ℓ hℓ w hw_sub hw_card
    by_cases hhi : t - 2 - i ≤ h.1
    · exact hmono (h2 h hhi ℓ hℓ w hw_sub hw_card)
    · have hh0 : h.1 = t - 3 - i := by omega
      by_cases hℓ_hi : t - 2 - i ≤ ℓ.1
      · rw [Finset.insert_comm]
        exact hmono (h2 ℓ hℓ_hi h hℓ.symm w hw_sub hw_card)
      · have hℓ_lt : ℓ.1 < h.1 := by
          have : ℓ.1 ≠ h.1 := Fin.val_ne_of_ne hℓ
          omega
        refine star_extend_step hk ht hwSize h2 h hh0 (starLowerCenter ℓ) w
          hw_sub hw_card (fun hm ↦ starLowerCenter_notMem_W ℓ (hw_sub hm)) ?_ ?_
        · intro z hEq
          have := congrArg Fin.val (Sigma.ext_iff.mp (Sum.inl.inj hEq)).1
          dsimp only at this; omega
        · intro h' hh' hEq
          have := starLowerCenter_injective hEq
          omega
  · intro h hh w hw_sub hw_card
    by_cases hhi : t - 2 - i ≤ h.1
    · exact hmono (h3 h hhi w hw_sub hw_card)
    · have hh0 : h.1 = t - 3 - i := by omega
      have hw_pos : 0 < #w := by omega
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hw_pos
      have hv_eq : insert v₁ (w.erase v₁) = w := Finset.insert_erase hv₁
      rw [← hv_eq]
      refine star_extend_step hk ht hwSize h2 h hh0 v₁ (w.erase v₁)
        ((Finset.erase_subset _ _).trans hw_sub)
        (by rw [Finset.card_erase_of_mem hv₁, hw_card]; omega) (Finset.notMem_erase _ _) ?_ ?_
      · intro z hEq
        rcases mem_starLowerW_iff.mp (hw_sub hv₁) with ⟨a, ha⟩
        rw [← ha] at hEq; cases hEq
      · intro h' _ hEq
        rcases mem_starLowerW_iff.mp (hw_sub hv₁) with ⟨a, ha⟩
        rw [← ha] at hEq; cases hEq

private lemma inv123_le {k t wSize : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 3 ≤ t)
    (hwSize : k + (t - 2) * (k - 2) ≤ wSize) :
    ∀ i : ℕ, i ≤ t - 3 →
      Inv1 k t wSize hk i ∧ Inv2 k t wSize hk i ∧ Inv3 k t wSize hk i := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro e he he0; exact (he0 he).elim
    · intro h hh; exact (Nat.not_lt.mpr hh h.2).elim
    · intro h hh; exact (Nat.not_lt.mpr hh h.2).elim
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨h2', h3'⟩ := inv2_inv3_step hk ht hwSize h2 h3
    exact ⟨inv1_step hk ht hi h1, h2', h3'⟩

private lemma not_subset_W_of_mem_starProc_pred {k t wSize : ℕ} [NeZero t] (hk : 2 ≤ k)
    (ht : 3 ≤ t) (hwSize : k + (t - 2) * (k - 2) ≤ wSize)
    {e : Finset (StarLowerVertex k t wSize)}
    (he : e ∈ (starProc k t wSize hk (t - 2)).edges) :
    ¬ e ⊆ starLowerW k t wSize := by
  classical
  have h1 : Inv1 k t wSize hk (t - 3) := (inv123_le hk ht hwSize (t - 3) le_rfl).1
  have hsubW_not0 : ∀ f : Finset (StarLowerVertex k t wSize),
      f ∈ (starLowerH0 hk wSize).edges → ∀ x ∈ f, x ∉ starLowerW k t wSize :=
    fun f hf x hxf hxW ↦ Finset.disjoint_left.mp (starLowerH0_edge_disjoint_W hk hf) hxf hxW
  intro heW
  rw [show t - 2 = (t - 3) + 1 by omega] at he
  by_cases he_prev : e ∈ (starProc k t wSize hk (t - 3)).edges
  · have he0 : e ∉ (starLowerH0 hk wSize).edges := fun h0 ↦ by
      have hcard := (starProc k t wSize hk (t - 3)).edge_card e he_prev
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #e)
      exact hsubW_not0 e h0 x hx (heW hx)
    obtain ⟨h, _, hmem⟩ := h1 e he_prev he0
    exact starLowerCenter_notMem_W h (heW hmem)
  · obtain ⟨u, hue, E, hE_sub, hE_card, hu_mem, hE_disj⟩ :=
      exists_center_flower_of_mem_bootstrapStep_sdiff hk
        (starProc k t wSize hk (t - 3)) he he_prev
    have huW : u ∈ starLowerW k t wSize := heW hue
    have hE_new : ∀ f ∈ E, ∃ h : Fin (t - 2), 1 ≤ h.1 ∧ starLowerCenter h ∈ f := fun f hf ↦ by
      have hf0 : f ∉ (starLowerH0 hk wSize).edges := fun h0 ↦
        hsubW_not0 f h0 u (hu_mem f hf) huW
      obtain ⟨h, hh, hmem⟩ := h1 f (hE_sub hf) hf0
      exact ⟨h, by omega, hmem⟩
    have hIco_card : #(Finset.Ico 1 (t - 2)) = t - 3 := by
      rw [Nat.card_Ico]; omega
    have hE_le : #E ≤ t - 3 := by
      rw [← hIco_card]
      have hex_sub : ∀ f : Finset (StarLowerVertex k t wSize), ∃ h : Fin (t - 2),
          f ∈ E → 1 ≤ h.1 ∧ starLowerCenter h ∈ f := fun f ↦ by
        by_cases hf : f ∈ E
        · obtain ⟨h, hh, hmem⟩ := hE_new f hf
          exact ⟨h, fun _ ↦ ⟨hh, hmem⟩⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ (hf h).elim⟩
      let pick : Finset (StarLowerVertex k t wSize) → ℕ := fun f ↦ (hex_sub f).choose.1
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro f hf
        exact Finset.mem_Ico.mpr ⟨((hex_sub f).choose_spec hf).1, (hex_sub f).choose.2⟩
      · intro f₁ hf₁ f₂ hf₂ hEq
        by_contra hne
        have hspec₁ := (hex_sub f₁).choose_spec hf₁
        have hspec₂ := (hex_sub f₂).choose_spec hf₂
        have hpick_eq : (hex_sub f₁).choose = (hex_sub f₂).choose := Fin.ext hEq
        have hu_ne : starLowerCenter (hex_sub f₁).choose ≠ u := fun huEq ↦
          starLowerCenter_notMem_W _ (huEq ▸ huW)
        have hm₁ : starLowerCenter (hex_sub f₁).choose ∈ f₁.erase u :=
          Finset.mem_erase.mpr ⟨hu_ne, hspec₁.2⟩
        have hm₂ : starLowerCenter (hex_sub f₁).choose ∈ f₂.erase u := by
          refine Finset.mem_erase.mpr ⟨hu_ne, ?_⟩
          rw [hpick_eq]
          exact hspec₂.2
        exact Finset.disjoint_left.mp (hE_disj hf₁ hf₂ hne) hm₁ hm₂
    omega

private lemma runningTime_starLowerH0_ge {k t wSize : ℕ} [NeZero t] (hk : 2 ≤ k) (ht : 3 ≤ t)
    (hwSize : k + (t - 2) * (k - 2) ≤ wSize) :
    t - 1 ≤ runningTime (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk)
      (starLowerH0 (t := t) hk wSize) := by
  classical
  obtain ⟨_, h2, h3⟩ := inv123_le hk ht hwSize (t - 3) le_rfl
  have hall_centers : ∀ h : Fin (t - 2), ∀ w : Finset (StarLowerVertex k t wSize),
      w ⊆ starLowerW k t wSize → #w = k - 1 →
        insert (starLowerCenter h) w ∈ (starProc k t wSize hk (t - 2)).edges := by
    intro h w hw_sub hw_card
    have hstep : insert (starLowerCenter h) w ∈
        (starProc k t wSize hk ((t - 3) + 1)).edges := by
      by_cases hh : 1 ≤ h.1
      · exact edges_subset_bootstrapStep _ _ (h3 h (by omega) w hw_sub hw_card)
      · have hh0 : h.1 = t - 3 - (t - 3) := by omega
        have hw_pos : 0 < #w := by omega
        obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hw_pos
        have hv_eq : insert v₁ (w.erase v₁) = w := Finset.insert_erase hv₁
        rw [← hv_eq]
        refine star_extend_step hk ht hwSize h2 h hh0 v₁ (w.erase v₁)
          ((Finset.erase_subset _ _).trans hw_sub)
          (by rw [Finset.card_erase_of_mem hv₁, hw_card]; omega) (Finset.notMem_erase _ _) ?_ ?_
        · intro z hEq
          rcases mem_starLowerW_iff.mp (hw_sub hv₁) with ⟨a, ha⟩
          rw [← ha] at hEq; cases hEq
        · intro h' _ hEq
          rcases mem_starLowerW_iff.mp (hw_sub hv₁) with ⟨a, ha⟩
          rw [← ha] at hEq; cases hEq
    rwa [show (t - 3) + 1 = t - 2 by omega] at hstep
  have hW_card : k ≤ #(starLowerW k t wSize) := by
    rw [card_starLowerW]; omega
  obtain ⟨e₀, he₀_sub, he₀_card⟩ := Finset.exists_subset_card_eq hW_card
  have he₀_pos : 0 < #e₀ := by omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp he₀_pos
  have hw₀_card : #(e₀.erase w₀) = k - 1 := by rw [Finset.card_erase_of_mem hw₀, he₀_card]
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < #(e₀.erase w₀))
  have hw₁_ne : w₁ ≠ w₀ := (Finset.mem_erase.mp hw₁).1
  have hw₁_e₀ : w₁ ∈ e₀ := (Finset.mem_erase.mp hw₁).2
  let u₀ : Finset (StarLowerVertex k t wSize) := (e₀.erase w₀).erase w₁
  have hu₀_card : #u₀ = k - 2 := by rw [Finset.card_erase_of_mem hw₁, hw₀_card]; omega
  have hu₀_sub : u₀ ⊆ e₀ := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  let A : Finset (StarLowerVertex k t wSize) := starLowerW k t wSize \ e₀
  have hA_size : ∑ _ ∈ (Finset.univ : Finset (Fin (t - 2))), (k - 2) ≤ #A := by
    have hA_ge : wSize - k ≤ #A := by
      have hle := Finset.card_le_card_sdiff_add_card (s := starLowerW k t wSize) (t := e₀)
      rw [card_starLowerW, he₀_card] at hle
      change wSize ≤ #A + k at hle
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨u, hu_mem, hu_disj⟩ :=
    exists_pairwiseDisjoint_finsets A (Finset.univ : Finset (Fin (t - 2))) (fun _ ↦ k - 2) hA_size
  let π : Fin t → StarLowerVertex k t wSize := fun j ↦
    if _ : j.1 = 0 then w₀
    else if hj : j.1 < t - 1 then starLowerCenter ⟨j.1 - 1, by omega⟩
    else w₁
  have hπ_0 : π 0 = w₀ := by simp [π]
  have hπ_last_of : ∀ {j : Fin t}, j.1 = t - 1 → π j = w₁ := fun hj ↦ by
    dsimp only [π]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hπ_last : π ⟨t - 1, by omega⟩ = w₁ := hπ_last_of rfl
  have hπ : Function.Injective π := fun j₁ j₂ hEq ↦ by
    dsimp only [π] at hEq
    split_ifs at hEq with h10 h11 h20 h21 h20' h21' h20'' h21''
    · exact Fin.ext (by omega)
    · exfalso
      rcases mem_starLowerW_iff.mp (he₀_sub hw₀) with ⟨a, ha⟩
      rw [← ha] at hEq; cases hEq
    · exact (hw₁_ne hEq.symm).elim
    · exfalso
      rcases mem_starLowerW_iff.mp (he₀_sub hw₀) with ⟨a, ha⟩
      rw [← ha] at hEq; cases hEq
    · have hval := congrArg Fin.val (Sigma.ext_iff.mp (Sum.inl.inj hEq)).1
      dsimp only at hval; exact Fin.ext (by omega)
    · exfalso
      rcases mem_starLowerW_iff.mp (he₀_sub hw₁_e₀) with ⟨a, ha⟩
      rw [← ha] at hEq; cases hEq
    · exact (hw₁_ne hEq).elim
    · exfalso
      rcases mem_starLowerW_iff.mp (he₀_sub hw₁_e₀) with ⟨a, ha⟩
      rw [← ha] at hEq; cases hEq
    · exact Fin.ext (by omega)
  let y : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset →
      Finset (StarLowerVertex k t wSize) := fun eg ↦
    let j := starLeaf eg
    if hj : j.1 < t - 1 then u ⟨j.1 - 1, by
      have hj0 : j.1 ≠ 0 := starLeaf_val_ne_zero eg
      omega⟩
    else u₀
  have hy_card : ∀ eg, #(y eg) = k - 2 := fun eg ↦ by
    dsimp only [y]
    split_ifs with hj
    · exact (hu_mem _ (Finset.mem_univ _)).2
    · exact hu₀_card
  have hy_disj_center : ∀ eg, Disjoint (y eg) (Finset.univ.image π) := fun eg ↦ by
    rw [Finset.disjoint_left]
    intro x hxy himg
    rcases Finset.mem_image.mp himg with ⟨j', _, rfl⟩
    dsimp only [y] at hxy
    split_ifs at hxy with hj
    · have hxA := (hu_mem _ (Finset.mem_univ _)).1 hxy
      rcases Finset.mem_sdiff.mp hxA with ⟨hxW, hxe₀⟩
      dsimp only [π] at hxW hxe₀
      split_ifs at hxW hxe₀
      · exact hxe₀ hw₀
      · exact starLowerCenter_notMem_W _ hxW
      · exact hxe₀ hw₁_e₀
    · dsimp only [u₀, π] at hxy
      split_ifs at hxy
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxy).2).1 rfl
      · exact starLowerCenter_notMem_W _ (he₀_sub (hu₀_sub hxy))
      · exact (Finset.mem_erase.mp hxy).1 rfl
  have hy_disj : (Set.univ : Set _).PairwiseDisjoint y := fun eg₁ _ eg₂ _ hne ↦ by
    have hval_ne : (starLeaf eg₁).1 ≠ (starLeaf eg₂).1 := fun h ↦
      hne (starLeaf_injective (Fin.ext h))
    have hj10 : (starLeaf eg₁).1 ≠ 0 := starLeaf_val_ne_zero eg₁
    have hj20 : (starLeaf eg₂).1 ≠ 0 := starLeaf_val_ne_zero eg₂
    dsimp only [Function.onFun, y]
    by_cases h1 : (starLeaf eg₁).1 < t - 1 <;> by_cases h2' : (starLeaf eg₂).1 < t - 1
    · rw [dite_eq_left h1, dite_eq_left h2']
      refine hu_disj (Finset.mem_univ _) (Finset.mem_univ _) fun hEq ↦ ?_
      have := congrArg Fin.val hEq
      dsimp only at this
      omega
    · rw [dite_eq_left h1, dite_eq_right h2', Finset.disjoint_left]
      intro x hx₁ hx₂
      exact (Finset.mem_sdiff.mp ((hu_mem _ (Finset.mem_univ _)).1 hx₁)).2 (hu₀_sub hx₂)
    · rw [dite_eq_right h1, dite_eq_left h2', Finset.disjoint_left]
      intro x hx₁ hx₂
      exact (Finset.mem_sdiff.mp ((hu_mem _ (Finset.mem_univ _)).1 hx₂)).2 (hu₀_sub hx₁)
    · exfalso; omega
  let eg₀ : ↥(SimpleGraph.starGraph (0 : Fin t)).edgeFinset :=
    ⟨s(0, ⟨t - 1, by omega⟩), starGraph_edge_mem_of_ne_zero (by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)⟩
  have hleaf_eg₀ : (starLeaf eg₀).1 = t - 1 := by
    have hmem : starLeaf eg₀ ∈ eg₀.1 := by
      rw [starGraph_edge_eq_starLeaf eg₀]; simp
    have hmem' : starLeaf eg₀ ∈ s((0 : Fin t), ⟨t - 1, by omega⟩) := hmem
    rcases Sym2.mem_iff.mp hmem' with h0 | h1
    · exact (starLeaf_ne_zero eg₀ h0).elim
    · exact congrArg Fin.val h1
  have heg₀ : eg₀.1.toFinset.image π ∪ y eg₀ = e₀ := by
    have hy0 : y eg₀ = u₀ := by
      dsimp only [y]
      exact dite_eq_right (by omega)
    rw [hy0]
    ext x
    simp only [eg₀, u₀, Finset.mem_union, Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff,
      Finset.mem_erase]
    constructor
    · rintro (⟨j, rfl | rfl, rfl⟩ | ⟨_, _, hxe⟩)
      · rw [hπ_0]; exact hw₀
      · rw [hπ_last]; exact hw₁_e₀
      · exact hxe
    · intro hxe
      by_cases hxw0 : x = w₀
      · left; exact ⟨0, Or.inl rfl, by rw [hπ_0, hxw0]⟩
      · by_cases hxw1 : x = w₁
        · left; exact ⟨⟨t - 1, by omega⟩, Or.inr rfl, by rw [hπ_last, hxw1]⟩
        · right; exact ⟨hxw1, hxw0, hxe⟩
  have he₀_step : e₀ ∈ (starProc k t wSize hk (t - 1)).edges := by
    have hstep : e₀ ∈ (starProc k t wSize hk ((t - 2) + 1)).edges := by
      change e₀ ∈ (bootstrapStep (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk)
        (starProc k t wSize hk (t - 2))).edges
      refine mem_bootstrapStep_of_star_completion hk (starProc k t wSize hk (t - 2)) he₀_card
        π hπ y hy_card hy_disj_center hy_disj eg₀ heg₀ fun eg hne ↦ ?_
      have hj_ne : (starLeaf eg).1 ≠ t - 1 := fun h ↦
        hne (starLeaf_injective (Fin.ext (h.trans hleaf_eg₀.symm)))
      have hj0 : (starLeaf eg).1 ≠ 0 := starLeaf_val_ne_zero eg
      have hj_lt : (starLeaf eg).1 < t - 1 := by omega
      let h' : Fin (t - 2) := ⟨(starLeaf eg).1 - 1, by omega⟩
      have hy_eq : y eg = u h' := by dsimp only [y]; exact dite_eq_left hj_lt
      have hπleaf : π (starLeaf eg) = starLowerCenter h' := by
        dsimp only [π]
        rw [dite_eq_right hj0, dite_eq_left hj_lt]
      have hpair : eg.1.toFinset.image π = {w₀, starLowerCenter h'} := by
        rw [starGraph_edge_eq_starLeaf eg]
        ext x
        simp only [Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl | rfl, rfl⟩
          · left; exact hπ_0
          · right; exact hπleaf
        · rintro (rfl | rfl)
          · exact ⟨0, Or.inl rfl, hπ_0⟩
          · exact ⟨starLeaf eg, Or.inr rfl, hπleaf⟩
      rw [hy_eq, hpair]
      have hset : ({w₀, starLowerCenter h'} : Finset _) ∪ u h' =
          insert (starLowerCenter h') (insert w₀ (u h')) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]
      have hu_spec := hu_mem h' (Finset.mem_univ _)
      have hw₀_not : w₀ ∉ u h' := fun hm ↦ (Finset.mem_sdiff.mp (hu_spec.1 hm)).2 hw₀
      refine hall_centers h' (insert w₀ (u h')) ?_ ?_
      · exact Finset.insert_subset_iff.mpr
          ⟨he₀_sub hw₀, hu_spec.1.trans Finset.sdiff_subset⟩
      · rw [Finset.card_insert_of_notMem hw₀_not, hu_spec.2]; omega
    rwa [show (t - 2) + 1 = t - 1 by omega] at hstep
  have he₀_not : e₀ ∉ (starProc k t wSize hk (t - 2)).edges := fun hm ↦
    not_subset_W_of_mem_starProc_pred hk ht hwSize hm he₀_sub
  have hne : starProc k t wSize hk (t - 2) ≠ starProc k t wSize hk (t - 1) := fun hEq ↦ by
    have hmem : e₀ ∈ (starProc k t wSize hk (t - 2)).edges := hEq ▸ he₀_step
    exact he₀_not hmem
  by_contra hlt
  have hle : runningTime (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk)
      (starLowerH0 (t := t) hk wSize) ≤ t - 2 := by omega
  have heq := bootstrapProcess_eq_of_runningTime_le
    (kExtension (SimpleGraph.starGraph (0 : Fin t)) k hk) (starLowerH0 (t := t) hk wSize) hle
  have heq' : starProc k t wSize hk (t - 2) = starProc k t wSize hk (t - 1) := by
    change bootstrapProcess _ _ (t - 2) = bootstrapProcess _ _ (t - 1)
    rwa [show t - 1 = t - 2 + 1 by omega]
  exact hne heq'

end InductionProof

/-! ### Main lower bound theorem (Proposition 1.2) -/

/-- **Proposition 1.2** (`prop:not absolute constant lower bound`): For integers `k ≥ 2` and
`t ≥ 1`, let `T = K_{1, t - 1}` be the star on `t` vertices. Then `M_{F^{(k)}(T)}(n) ≥ t - 1`
for all sufficiently large `n`. -/
theorem star_lower_bound {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      t - 1 ≤ maxRunningTime
        (kExtension (SimpleGraph.starGraph (⟨0, ht⟩ : Fin t)) k hk) n := by
  have : NeZero t := ⟨by omega⟩
  have hzero : (⟨0, ht⟩ : Fin t) = 0 := rfl
  rw [hzero]
  rcases Nat.lt_trichotomy t 2 with ht1 | rfl | ht3
  · refine ⟨0, fun n _ ↦ ?_⟩
    have ht_eq : t = 1 := by omega
    simp [ht_eq]
  · refine ⟨k, fun n hn ↦ ?_⟩
    exact star_lower_bound_two hk hn
  · refine ⟨starLowerBaseCard k t + k + (t - 2) * (k - 2), fun n hn ↦ ?_⟩
    let wSize := n - starLowerBaseCard k t
    have hwSize : k + (t - 2) * (k - 2) ≤ wSize := by omega
    have hcard : Fintype.card (StarLowerVertex k t wSize) = n := by
      rw [card_starLowerVertex]; omega
    exact (runningTime_starLowerH0_ge hk ht3 hwSize).trans
      (runningTime_le_maxRunningTime _ (starLowerH0 (t := t) hk wSize) hcard)

end Papers.arxiv_2604_04607
