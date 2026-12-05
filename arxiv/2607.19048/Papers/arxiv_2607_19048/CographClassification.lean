module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, "Cographs and Minimum
   Diamond-Generating Edge Sets in Boolean Lattices", arXiv:2607.19048,
   https://arxiv.org/abs/2607.19048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Papers.arxiv_2607_19048.GraphSeed

/-!
# Cographs Generate, Twin-Trigger Converse, and Minimum-Generator Classification

This module completes the formalization of Mahesh Ramani's paper *Cographs and Minimum
Diamond-Generating Edge Sets in Boolean Lattices* (`arXiv:2607.19048v1`), connecting cographs
and graph twins to neighborhood diamond seeds $S_G = \{e_v(N_G(v)) : v \in X\}$ in the Boolean
lattice $\mathcal{B}_X$:

1. **Cographs generate**:
   - `SimpleGraph.isDiamondGenerating_diamondSeed_of_isCograph`: if $G$ is a finite cograph on
     `X`, then $S_G$ diamond-generates $\mathcal{B}_X$, proven by induction through disconnected
     (bottom-face) and co-disconnected (top-face) decompositions.
2. **Twin-trigger equivalence and converse**:
   - `SimpleGraph.exists_diamond_lowerHalf_eq_iff_isFalseTwin` and
     `SimpleGraph.exists_diamond_upperHalf_eq_iff_isTrueTwin`: for distinct vertices $i \neq j$, the
     seed edges $e_i(N_G(i))$ and $e_j(N_G(j))$ form a diamond lower half iff $i, j$ are false
     twins and an upper half iff $i, j$ are true twins.
   - `SimpleGraph.isDiamondClosed_diamondSeed_iff_not_hasTwinPair`: $S_G$ is diamond-closed iff
     `G` has no pair of twins.
   - `BooleanLattice.IsDiamondGenerating.hasTwinPair_of_nontrivial`: if $|X| \ge 2$ and $S_G$
     diamond-generates $\mathcal{B}_X$, then $G$ has a twin pair.
   - `SimpleGraph.isCograph_of_isDiamondGenerating_diamondSeed` and
     `SimpleGraph.isDiamondGenerating_diamondSeed_iff_isCograph`: $S_G$ diamond-generates
     $\mathcal{B}_X$ iff $G$ is a cograph.
   - `SimpleGraph.diamondClosure_diamondSeed_pathGraph_four` and
     `SimpleGraph.not_isDiamondGenerating_diamondSeed_pathGraph_four`: $P_4$ generates no new
     cover edges in diamond closure and fails to diamond-generate $\mathcal{B}_{V(P_4)}$.
3. **Main classification, counting bijection, and separation witnesses**:
   - `BooleanLattice.main_classification` and `SimpleGraph.existsUnique_cograph_diamondSeed_eq`:
     complete cardinality lower bound, cograph characterization, and unique cograph encoding of all
     minimum diamond-generating sets on every finite type `X`.
   - `SimpleGraph.cographSeedEquiv`, `SimpleGraph.bijOn_diamondSeed_cographs`,
     `SimpleGraph.natCard_cographs_eq_natCard_minDiamondGenerating`, and
     `SimpleGraph.natCard_cographs_fin_eq_natCard_minDiamondGenerating`.
   - Concrete intended-domain witnesses on `cycleGraph 4`, `⊤ : SimpleGraph (Fin 3)`,
     `cycleGraph 5`, and a non-symmetric full-direction `Fin 2` seed failing diamond generation.

## Main declarations

* `SimpleGraph.isDiamondGenerating_diamondSeed_of_isCograph`
* `SimpleGraph.exists_diamond_lowerHalf_eq_iff_isFalseTwin`,
  `SimpleGraph.exists_diamond_upperHalf_eq_iff_isTrueTwin`,
  `SimpleGraph.isDiamondClosed_diamondSeed_iff_not_hasTwinPair`
* `BooleanLattice.IsDiamondGenerating.hasTwinPair_of_nontrivial`,
  `SimpleGraph.isCograph_of_isDiamondGenerating_diamondSeed`,
  `SimpleGraph.isDiamondGenerating_diamondSeed_iff_isCograph`
* `SimpleGraph.diamondClosure_diamondSeed_pathGraph_four`,
  `SimpleGraph.not_isDiamondGenerating_diamondSeed_pathGraph_four`
* `BooleanLattice.main_classification`, `SimpleGraph.existsUnique_cograph_diamondSeed_eq`
* `SimpleGraph.cographSeedEquiv`, `SimpleGraph.bijOn_diamondSeed_cographs`,
  `SimpleGraph.natCard_cographs_eq_natCard_minDiamondGenerating`,
  `SimpleGraph.natCard_cographs_fin_eq_natCard_minDiamondGenerating`

## Source correspondence

Formalizes Sections 1 and 5–7 of `arXiv:2607.19048v1` (`diamond_arxiv_v1.tex`; Section 4
 is proved as
`SimpleGraph.isCograph_iff_forall_induce_hasTwinPair` in
`PaperLib.Combinatorics.StructuralDecomposition.Twin`):
* : `SimpleGraph.isDiamondGenerating_diamondSeed_of_isCograph`.
* : `SimpleGraph.exists_diamond_lowerHalf_eq_iff_isFalseTwin`,
  `SimpleGraph.exists_diamond_upperHalf_eq_iff_isTrueTwin`.
* : `BooleanLattice.IsDiamondGenerating.hasTwinPair_of_nontrivial`.
* : `SimpleGraph.isCograph_of_isDiamondGenerating_diamondSeed`,
  `SimpleGraph.isDiamondGenerating_diamondSeed_iff_isCograph`.
* : `SimpleGraph.diamondClosureStep_diamondSeed_pathGraph_four`,
  `SimpleGraph.diamondClosure_diamondSeed_pathGraph_four`,
  `SimpleGraph.not_isDiamondGenerating_diamondSeed_pathGraph_four`.
* : `BooleanLattice.main_classification` (extending to arbitrary finite `X`,
  including `IsEmpty X`), `SimpleGraph.existsUnique_cograph_diamondSeed_eq`.
* : `SimpleGraph.cographSeedEquiv`,
  `SimpleGraph.bijOn_diamondSeed_cographs`,
  `SimpleGraph.natCard_cographs_eq_natCard_minDiamondGenerating`,
  `SimpleGraph.natCard_cographs_fin_eq_natCard_minDiamondGenerating`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set

/-! ### Cographs generate -/

namespace SimpleGraph

section CographsGenerate

private lemma isDiamondGenerating_diamondSeed_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W], Fintype.card W = n →
      ∀ {G : SimpleGraph W}, G.IsCograph → BooleanLattice.IsDiamondGenerating G.diamondSeed := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ hcard G hG
    classical
    by_cases hsub : Subsingleton W
    · have hbot : G = ⊥ := by
        ext u v
        simp [Subsingleton.elim u v]
      rw [hbot, SimpleGraph.diamondSeed_bot]
      exact BooleanLattice.isDiamondGenerating_botStar W
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      have card_lt_part : ∀ (Y : Set W) (b : W), b ∉ Y → Fintype.card Y < n := by
        intro Y b hb
        subst hcard
        exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : Y → W) Subtype.coe_injective
          (b := b) fun ⟨⟨_, hy⟩, hyb⟩ ↦ hb (hyb ▸ hy)
      rcases hG.not_preconnected_or_not_preconnected_compl with hdisc | hdiscC
      · simp only [Preconnected, not_forall] at hdisc
        obtain ⟨u₀, v₀, hnr⟩ := hdisc
        let A : Set W := {w | G.Reachable u₀ w}
        have hnoA : ∀ ⦃x y : W⦄, x ∈ A → y ∉ A → ¬ G.Adj x y :=
          fun _ _ hx hy hadj ↦ hy (hx.trans hadj.reachable)
        have hnoAc : ∀ ⦃x y : W⦄, x ∈ Aᶜ → y ∉ Aᶜ → ¬ G.Adj x y :=
          fun _ _ hx hy hadj ↦ hx (not_not.mp hy |>.trans hadj.symm.reachable)
        have gen_bot_part : ∀ (Y : Set W) (b : W), b ∉ Y →
            (∀ ⦃x y : W⦄, x ∈ Y → y ∉ Y → ¬ G.Adj x y) →
            ∀ i ∈ Y, BooleanLattice.CoverEdge.botEdge i ∈
              BooleanLattice.diamondClosure G.diamondSeed := by
          intro Y b hb hnoY i hi
          have hgenY : BooleanLattice.IsDiamondGenerating (G.induce Y).diamondSeed :=
            ih (Fintype.card Y) (card_lt_part Y b hb) rfl (hG.induce Y)
          have hbotY : BooleanLattice.CoverEdge.botEdge (⟨i, hi⟩ : Y) ∈
              BooleanLattice.diamondClosure (G.induce Y).diamondSeed := by
            rw [BooleanLattice.isDiamondGenerating_iff.mp hgenY]
            exact mem_univ _
          have hlifted :=
            BooleanLattice.liftBotFace_image_diamondClosure_subset Y (G.induce Y).diamondSeed
              ⟨BooleanLattice.CoverEdge.botEdge ⟨i, hi⟩, hbotY, rfl⟩
          rw [BooleanLattice.liftBotFace_botEdge] at hlifted
          exact BooleanLattice.diamondClosure_mono
            (SimpleGraph.liftBotFace_image_diamondSeed_induce_subset hnoY) hlifted
        have hbot : BooleanLattice.botStar W ⊆ BooleanLattice.diamondClosure G.diamondSeed := by
          rintro _ ⟨i, rfl⟩
          by_cases hiA : i ∈ A
          · exact gen_bot_part A v₀ hnr hnoA i hiA
          · exact gen_bot_part Aᶜ u₀ (fun h ↦ h Reachable.rfl) hnoAc i hiA
        exact (BooleanLattice.isDiamondGenerating_botStar W).of_diamondClosure_subset hbot
      · simp only [Preconnected, not_forall] at hdiscC
        obtain ⟨u₀, v₀, hnrC⟩ := hdiscC
        let A : Set W := {w | Gᶜ.Reachable u₀ w}
        have hallA : ∀ ⦃x y : W⦄, x ∈ A → y ∉ A → G.Adj x y := by
          intro x y hx hy
          by_contra hnadj
          have hne : x ≠ y := fun heq ↦ hy (heq ▸ hx)
          exact hy (hx.trans (Adj.reachable ⟨hne, hnadj⟩))
        have hallAc : ∀ ⦃x y : W⦄, x ∈ Aᶜ → y ∉ Aᶜ → G.Adj x y :=
          fun x y hx hy ↦ (hallA (not_not.mp hy) hx).symm
        have gen_top_part : ∀ (Y : Set W) (b : W), b ∉ Y →
            (∀ ⦃x y : W⦄, x ∈ Y → y ∉ Y → G.Adj x y) →
            ∀ i ∈ Y, BooleanLattice.CoverEdge.topEdge i ∈
              BooleanLattice.diamondClosure G.diamondSeed := by
          intro Y b hb hallY i hi
          have hgenY : BooleanLattice.IsDiamondGenerating (G.induce Y).diamondSeed :=
            ih (Fintype.card Y) (card_lt_part Y b hb) rfl (hG.induce Y)
          have htopY : BooleanLattice.CoverEdge.topEdge (⟨i, hi⟩ : Y) ∈
              BooleanLattice.diamondClosure (G.induce Y).diamondSeed := by
            rw [BooleanLattice.isDiamondGenerating_iff.mp hgenY]
            exact mem_univ _
          have hlifted :=
            BooleanLattice.liftTopFace_image_diamondClosure_subset Y (G.induce Y).diamondSeed
              ⟨BooleanLattice.CoverEdge.topEdge ⟨i, hi⟩, htopY, rfl⟩
          rw [BooleanLattice.liftTopFace_topEdge] at hlifted
          exact BooleanLattice.diamondClosure_mono
            (SimpleGraph.liftTopFace_image_diamondSeed_induce_subset hallY) hlifted
        have htop : BooleanLattice.topStar W ⊆ BooleanLattice.diamondClosure G.diamondSeed := by
          rintro _ ⟨i, rfl⟩
          by_cases hiA : i ∈ A
          · exact gen_top_part A v₀ hnrC hallA i hiA
          · exact gen_top_part Aᶜ u₀ (fun h ↦ h Reachable.rfl) hallAc i hiA
        exact (BooleanLattice.isDiamondGenerating_topStar W).of_diamondClosure_subset htop

/-- **Cographs generate**: if `G` is a finite cograph on `X`,
then its neighborhood seed `G.diamondSeed` diamond-generates $\mathcal{B}_X$. -/
theorem isDiamondGenerating_diamondSeed_of_isCograph {X : Type*} [Finite X] {G : SimpleGraph X}
    (hG : G.IsCograph) : BooleanLattice.IsDiamondGenerating G.diamondSeed := by
  let _ : Fintype X := Fintype.ofFinite X
  exact isDiamondGenerating_diamondSeed_aux (Fintype.card X) rfl hG

end CographsGenerate

/-! ### Twin-trigger equivalence and converse (–) -/

section Converse

variable {X : Type*}

/-- **Twin-trigger equivalence, lower half**: for distinct vertices
`i ≠ j` of `G`, the seed edges `G.neighborCoverEdge i` and `G.neighborCoverEdge j` form the lower
half of a diamond if and only if `i` and `j` are false twins in `G`. -/
theorem exists_diamond_lowerHalf_eq_iff_isFalseTwin {G : SimpleGraph X} {i j : X} (hij : i ≠ j) :
    (∃ d : BooleanLattice.Diamond X,
      d.lowerHalf = {G.neighborCoverEdge i, G.neighborCoverEdge j}) ↔ G.IsFalseTwin i j := by
  refine ⟨fun ⟨d, hd⟩ ↦ isFalseTwin_iff_neighborSet_eq.mpr ⟨hij, ?_⟩, fun h ↦ ?_⟩
  · have hi : G.neighborCoverEdge i ∈ d.lowerHalf := by rw [hd]; exact mem_insert _ _
    have hj : G.neighborCoverEdge j ∈ d.lowerHalf := by rw [hd]; exact Or.inr rfl
    rw [d.lowerHalf_def] at hi hj
    have hbi : G.neighborSet i = d.base := by
      rcases hi with h1 | h2
      · rw [← G.neighborCoverEdge_base i, h1, d.lowerFst_base]
      · rw [← G.neighborCoverEdge_base i, h2, d.lowerSnd_base]
    have hbj : G.neighborSet j = d.base := by
      rcases hj with h1 | h2
      · rw [← G.neighborCoverEdge_base j, h1, d.lowerFst_base]
      · rw [← G.neighborCoverEdge_base j, h2, d.lowerSnd_base]
    exact hbi.trans hbj.symm
  · obtain ⟨hne, hN⟩ := isFalseTwin_iff_neighborSet_eq.mp h
    let d : BooleanLattice.Diamond X :=
      ⟨G.neighborSet i, i, j, G.loopless.irrefl i, fun hj ↦ by
        have hj' : j ∈ G.neighborSet j := hN ▸ hj
        exact G.loopless.irrefl j hj', hne⟩
    refine ⟨d, ?_⟩
    have hf : d.lowerFst = G.neighborCoverEdge i := BooleanLattice.CoverEdge.ext rfl rfl
    have hs : d.lowerSnd = G.neighborCoverEdge j := BooleanLattice.CoverEdge.ext hN rfl
    rw [d.lowerHalf_def, hf, hs]

/-- **Twin-trigger equivalence, upper half**: for distinct vertices
`i ≠ j` of `G`, the seed edges `G.neighborCoverEdge i` and `G.neighborCoverEdge j` form the upper
half of a diamond if and only if `i` and `j` are true twins in `G`. -/
theorem exists_diamond_upperHalf_eq_iff_isTrueTwin {G : SimpleGraph X} {i j : X} (hij : i ≠ j) :
    (∃ d : BooleanLattice.Diamond X,
      d.upperHalf = {G.neighborCoverEdge i, G.neighborCoverEdge j}) ↔ G.IsTrueTwin i j := by
  refine ⟨fun ⟨d, hd⟩ ↦ isTrueTwin_iff_insert_neighborSet_eq.mpr ⟨hij, ?_⟩, fun h ↦ ?_⟩
  · have hi : G.neighborCoverEdge i ∈ d.upperHalf := by rw [hd]; exact mem_insert _ _
    have hj : G.neighborCoverEdge j ∈ d.upperHalf := by rw [hd]; exact Or.inr rfl
    rw [d.upperHalf_def] at hi hj
    have htarget_eq : d.upperFst.target = d.upperSnd.target := by
      simp only [BooleanLattice.CoverEdge.target_def, d.upperFst_base, d.upperFst_dir,
        d.upperSnd_base, d.upperSnd_dir]
      exact insert_comm d.fst d.snd (s := d.base)
    have hti : (G.neighborCoverEdge i).target = d.upperFst.target := by
      rcases hi with h1 | h2
      · rw [h1]
      · rw [h2, htarget_eq]
    have htj : (G.neighborCoverEdge j).target = d.upperFst.target := by
      rcases hj with h1 | h2
      · rw [h1]
      · rw [h2, htarget_eq]
    rw [← G.neighborCoverEdge_target i, ← G.neighborCoverEdge_target j]
    exact hti.trans htj.symm
  · obtain ⟨hne, hins⟩ := isTrueTwin_iff_insert_neighborSet_eq.mp h
    let A : Set X := G.neighborSet i \ {j}
    have hiA : i ∉ A := fun hm ↦ G.loopless.irrefl i hm.1
    have hjA : j ∉ A := fun hm ↦ hm.2 rfl
    let d : BooleanLattice.Diamond X := ⟨A, i, j, hiA, hjA, hne⟩
    refine ⟨d, ?_⟩
    have hf_base : d.upperFst.base = G.neighborSet i := by
      change insert j (G.neighborSet i \ {j}) = G.neighborSet i
      exact Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem h.adj)
    have hs_base : d.upperSnd.base = G.neighborSet j := by
      change insert i (G.neighborSet i \ {j}) = G.neighborSet j
      ext w
      constructor
      · rintro (rfl | ⟨hw, hwj⟩)
        · exact h.adj.symm
        · have hm : w ∈ insert j (G.neighborSet j) := hins ▸ Or.inr hw
          exact hm.resolve_left (fun heq ↦ hwj (mem_singleton_iff.mpr heq))
      · intro hw
        by_cases hwi : w = i
        · exact Or.inl hwi
        · refine Or.inr ⟨?_, fun heq ↦ G.loopless.irrefl j (mem_singleton_iff.mp heq ▸ hw)⟩
          have hm : w ∈ insert i (G.neighborSet i) := hins.symm ▸ Or.inr hw
          exact hm.resolve_left hwi
    have hf : d.upperFst = G.neighborCoverEdge i := BooleanLattice.CoverEdge.ext hf_base rfl
    have hs : d.upperSnd = G.neighborCoverEdge j := BooleanLattice.CoverEdge.ext hs_base rfl
    rw [d.upperHalf_def, hf, hs]

/-- A neighborhood seed `G.diamondSeed` is diamond-closed if and only if `G` contains no pair of
twins. -/
theorem isDiamondClosed_diamondSeed_iff_not_hasTwinPair (G : SimpleGraph X) :
    BooleanLattice.IsDiamondClosed G.diamondSeed ↔ ¬ G.HasTwinPair := by
  constructor
  · intro hclosed ⟨u, v, huv⟩
    have htrig : ∃ d : BooleanLattice.Diamond X, d.IsTriggered G.diamondSeed := by
      rcases huv.isFalseTwin_or_isTrueTwin with hft | htt
      · obtain ⟨d, hd⟩ := (exists_diamond_lowerHalf_eq_iff_isFalseTwin huv.ne).mpr hft
        refine ⟨d, Or.inl ?_⟩
        rw [hd]
        rintro e (rfl | rfl) <;> exact G.neighborCoverEdge_mem_diamondSeed _
      · obtain ⟨d, hd⟩ := (exists_diamond_upperHalf_eq_iff_isTrueTwin huv.ne).mpr htt
        refine ⟨d, Or.inr ?_⟩
        rw [hd]
        rintro e (rfl | rfl) <;> exact G.neighborCoverEdge_mem_diamondSeed _
    obtain ⟨d, hd⟩ := htrig
    have hedge := hclosed d hd
    have hlow : d.lowerFst ∈ G.diamondSeed := hedge d.lowerFst_mem_edgeSet
    have hup : d.upperFst ∈ G.diamondSeed := hedge d.upperFst_mem_edgeSet
    rw [mem_diamondSeed_iff, d.lowerFst_base, d.lowerFst_dir] at hlow
    rw [mem_diamondSeed_iff, d.upperFst_base, d.upperFst_dir] at hup
    have hbad : d.snd ∈ d.base := by
      have hm : d.snd ∈ insert d.snd d.base := mem_insert _ _
      rwa [hup, ← hlow] at hm
    exact d.snd_notMem hbad
  · intro hnotwin d htrig
    exfalso
    rcases htrig with hL | hU
    · have h1 := hL d.lowerFst_mem_lowerHalf
      have h2 := hL d.lowerSnd_mem_lowerHalf
      rw [mem_diamondSeed_iff, d.lowerFst_base, d.lowerFst_dir] at h1
      rw [mem_diamondSeed_iff, d.lowerSnd_base, d.lowerSnd_dir] at h2
      have hft : G.IsFalseTwin d.fst d.snd :=
        isFalseTwin_iff_neighborSet_eq.mpr ⟨d.ne, h1.symm.trans h2⟩
      exact hnotwin (HasTwinPair.of_isFalseTwin hft)
    · have h1 := hU d.upperFst_mem_upperHalf
      have h2 := hU d.upperSnd_mem_upperHalf
      rw [mem_diamondSeed_iff, d.upperFst_base, d.upperFst_dir] at h1
      rw [mem_diamondSeed_iff, d.upperSnd_base, d.upperSnd_dir] at h2
      have heq1 : G.neighborCoverEdge d.fst = d.upperFst :=
        BooleanLattice.CoverEdge.ext h1.symm rfl
      have heq2 : G.neighborCoverEdge d.snd = d.upperSnd :=
        BooleanLattice.CoverEdge.ext h2.symm rfl
      have hhalf : d.upperHalf =
          {G.neighborCoverEdge d.fst, G.neighborCoverEdge d.snd} := by
        rw [d.upperHalf_def, heq1, heq2]
      have htt : G.IsTrueTwin d.fst d.snd :=
        (exists_diamond_upperHalf_eq_iff_isTrueTwin d.ne).mp ⟨d, hhalf⟩
      exact hnotwin (HasTwinPair.of_isTrueTwin htt)

/-- **A generating neighborhood seed has twins**: if `|X| ≥ 2` and
`G.diamondSeed` diamond-generates $\mathcal{B}_X$, then `G` contains a pair of twins. -/
theorem _root_.BooleanLattice.IsDiamondGenerating.hasTwinPair_of_nontrivial
    [Finite X] [Nontrivial X] {G : SimpleGraph X}
    (h : BooleanLattice.IsDiamondGenerating G.diamondSeed) : G.HasTwinPair := by
  by_contra hnotwin
  have hclosed : BooleanLattice.IsDiamondClosed G.diamondSeed :=
    (isDiamondClosed_diamondSeed_iff_not_hasTwinPair G).mpr hnotwin
  have hcl : BooleanLattice.diamondClosure G.diamondSeed = G.diamondSeed :=
    BooleanLattice.diamondClosure_eq_self_of_isDiamondClosed hclosed
  have huniv : G.diamondSeed = Set.univ := by
    rw [← hcl, BooleanLattice.isDiamondGenerating_iff.mp h]
  have hcard_lt : Nat.card X < Nat.card (BooleanLattice.CoverEdge X) :=
    BooleanLattice.card_lt_natCard_coverEdge X
  rw [← G.ncard_diamondSeed, huniv, Set.ncard_univ] at hcard_lt
  exact Nat.lt_irrefl _ hcard_lt

/-- **Converse**: if `G.diamondSeed` diamond-generates $\mathcal{B}_X$,
then `G` is a cograph. -/
theorem isCograph_of_isDiamondGenerating_diamondSeed [Finite X] {G : SimpleGraph X}
    (h : BooleanLattice.IsDiamondGenerating G.diamondSeed) : G.IsCograph := by
  rw [isCograph_iff_forall_induce_hasTwinPair]
  intro S hS
  have : Nontrivial S := Set.nontrivial_coe_sort.mpr hS
  exact (h.diamondSeed_induce S).hasTwinPair_of_nontrivial

/-- **Cograph characterization of generating neighborhood seeds**: on a finite type `X`,
`G.diamondSeed` diamond-generates $\mathcal{B}_X$ if and only if `G` is a cograph. -/
theorem isDiamondGenerating_diamondSeed_iff_isCograph [Finite X] (G : SimpleGraph X) :
    BooleanLattice.IsDiamondGenerating G.diamondSeed ↔ G.IsCograph :=
  ⟨isCograph_of_isDiamondGenerating_diamondSeed, isDiamondGenerating_diamondSeed_of_isCograph⟩

/-- **First obstruction** step: the first synchronous diamond-closure round on
`(pathGraph 4).diamondSeed` adds no new cover edges. -/
theorem diamondClosureStep_diamondSeed_pathGraph_four :
    BooleanLattice.diamondClosureStep (pathGraph 4).diamondSeed = (pathGraph 4).diamondSeed := by
  rw [BooleanLattice.diamondClosureStep_eq_self_iff,
    isDiamondClosed_diamondSeed_iff_not_hasTwinPair]
  exact not_hasTwinPair_pathGraph_four

/-- **First obstruction**: the diamond closure of `(pathGraph 4).diamondSeed`
equals `(pathGraph 4).diamondSeed` itself. -/
theorem diamondClosure_diamondSeed_pathGraph_four :
    BooleanLattice.diamondClosure (pathGraph 4).diamondSeed = (pathGraph 4).diamondSeed := by
  rw [BooleanLattice.diamondClosure_eq_self_of_isDiamondClosed]
  exact (isDiamondClosed_diamondSeed_iff_not_hasTwinPair (pathGraph 4)).mpr
    not_hasTwinPair_pathGraph_four

/-- **First obstruction**: `(pathGraph 4).diamondSeed` is not
diamond-generating. -/
theorem not_isDiamondGenerating_diamondSeed_pathGraph_four :
    ¬ BooleanLattice.IsDiamondGenerating (pathGraph 4).diamondSeed := by
  rw [isDiamondGenerating_diamondSeed_iff_isCograph]
  exact not_isCograph_pathGraph_four

end Converse

end SimpleGraph

/-! ### Main classification and counting bijection -/

namespace SimpleGraph

/-- Every diamond-generating set of cover edges on a finite type `X` with cardinality `Nat.card X`
equals `G.diamondSeed` for a unique cograph `G` on `X`. -/
theorem existsUnique_cograph_diamondSeed_eq {X : Type*} [Finite X]
    {S : Set (BooleanLattice.CoverEdge X)} (hS : BooleanLattice.IsDiamondGenerating S)
    (hcard : S.ncard = Nat.card X) :
    ∃! G : SimpleGraph X, G.IsCograph ∧ G.diamondSeed = S := by
  obtain ⟨G, hGS, huniq⟩ := existsUnique_simpleGraph_diamondSeed_eq hS hcard
  have hGcog : G.IsCograph :=
    (isDiamondGenerating_diamondSeed_iff_isCograph G).mp (hGS.symm ▸ hS)
  exact ⟨G, ⟨hGcog, hGS⟩, fun G' ⟨_, hG'S⟩ ↦ huniq G' hG'S⟩

end SimpleGraph

namespace BooleanLattice

/-- **Main classification**: for every finite type `X` (generalizing the
nonempty case in the source to include empty `X` as well):
1. every diamond-generating subset of $E(\mathcal{B}_X)$ has cardinality at least `Nat.card X`,
   and this bound is attained;
2. for a simple graph `G` on `X`, `G.diamondSeed` diamond-generates $\mathcal{B}_X$ iff `G` is a
   cograph;
3. every diamond-generating set of cardinality `Nat.card X` equals `G.diamondSeed` for a unique
   cograph `G` on `X`. -/
theorem main_classification (X : Type*) [Finite X] :
    ((∀ S : Set (CoverEdge X), IsDiamondGenerating S → Nat.card X ≤ S.ncard) ∧
      ∃ S : Set (CoverEdge X), IsDiamondGenerating S ∧ S.ncard = Nat.card X) ∧
    (∀ G : SimpleGraph X, IsDiamondGenerating G.diamondSeed ↔ G.IsCograph) ∧
    (∀ S : Set (CoverEdge X), IsDiamondGenerating S → S.ncard = Nat.card X →
      ∃! G : SimpleGraph X, G.IsCograph ∧ G.diamondSeed = S) :=
  ⟨minSize_classification X, SimpleGraph.isDiamondGenerating_diamondSeed_iff_isCograph,
    fun _ hS hcard ↦ SimpleGraph.existsUnique_cograph_diamondSeed_eq hS hcard⟩

end BooleanLattice

namespace SimpleGraph

/-- **Counting bijection**: bundled bijection $G \mapsto S_G$ from
labeled cographs on a finite type `X` to minimum-cardinality diamond-generating cover-edge sets of
$\mathcal{B}_X$. -/
noncomputable def cographSeedEquiv (X : Type*) [Finite X] :
    {G : SimpleGraph X // G.IsCograph} ≃
      {S : Set (BooleanLattice.CoverEdge X) // BooleanLattice.IsMinDiamondGenerating S} :=
  Equiv.ofBijective
    (fun G ↦ ⟨G.1.diamondSeed,
      BooleanLattice.isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq.mpr
        ⟨(isDiamondGenerating_diamondSeed_iff_isCograph G.1).mpr G.2,
          G.1.ncard_diamondSeed⟩⟩)
    ⟨fun G₁ G₂ heq ↦ Subtype.ext (diamondSeed_injective X (congrArg Subtype.val heq)),
      fun S ↦ by
        obtain ⟨hgen, hcard⟩ :=
          BooleanLattice.isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq.mp S.2
        obtain ⟨G, ⟨hGcog, hGS⟩, _⟩ := existsUnique_cograph_diamondSeed_eq hgen hcard
        exact ⟨⟨G, hGcog⟩, Subtype.ext hGS⟩⟩

@[simp]
theorem cographSeedEquiv_apply {X : Type*} [Finite X] (G : {G : SimpleGraph X // G.IsCograph}) :
    (cographSeedEquiv X G : Set (BooleanLattice.CoverEdge X)) = G.1.diamondSeed := rfl

/-- Set-level bijection form of : `SimpleGraph.diamondSeed` maps the set of
cographs on `X` bijectively onto the set of minimum-cardinality diamond-generating sets of
cover edges in $\mathcal{B}_X$. -/
theorem bijOn_diamondSeed_cographs (X : Type*) [Finite X] :
    Set.BijOn SimpleGraph.diamondSeed
      {G : SimpleGraph X | G.IsCograph}
      {S : Set (BooleanLattice.CoverEdge X) | BooleanLattice.IsMinDiamondGenerating S} := by
  refine ⟨fun G hG ↦ BooleanLattice.isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq.mpr
      ⟨(isDiamondGenerating_diamondSeed_iff_isCograph G).mpr hG, G.ncard_diamondSeed⟩,
    fun G₁ _ G₂ _ h ↦ diamondSeed_injective X h, fun S hS ↦ ?_⟩
  obtain ⟨hgen, hcard⟩ :=
    BooleanLattice.isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq.mp hS
  obtain ⟨G, ⟨hGcog, hGS⟩, _⟩ := existsUnique_cograph_diamondSeed_eq hgen hcard
  exact ⟨G, hGcog, hGS⟩

/-- Equicardinality of labeled cographs on `X` and minimum-cardinality diamond-generating edge
sets in $\mathcal{B}_X$. -/
theorem natCard_cographs_eq_natCard_minDiamondGenerating (X : Type*) [Finite X] :
    Nat.card {G : SimpleGraph X // G.IsCograph} =
      Nat.card {S : Set (BooleanLattice.CoverEdge X) //
        BooleanLattice.IsMinDiamondGenerating S} :=
  Nat.card_congr (cographSeedEquiv X)

/-- Specialization of  to labeled vertices `Fin n`. -/
theorem natCard_cographs_fin_eq_natCard_minDiamondGenerating (n : ℕ) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsCograph} =
      Nat.card {S : Set (BooleanLattice.CoverEdge (Fin n)) //
        BooleanLattice.IsMinDiamondGenerating S} :=
  natCard_cographs_eq_natCard_minDiamondGenerating (Fin n)

/-! ### Intended-domain witnesses and sharpness separations -/

section Witnesses

/-- Non-star minimum diamond-generating witness: the `4`-cycle `cycleGraph 4` is a connected
nontrivial false-twin cograph, so `(cycleGraph 4).diamondSeed` is minimum diamond-generating. -/
theorem isMinDiamondGenerating_diamondSeed_cycleGraph_four :
    BooleanLattice.IsMinDiamondGenerating (cycleGraph 4).diamondSeed :=
  BooleanLattice.isMinDiamondGenerating_iff_isDiamondGenerating_and_ncard_eq.mpr
    ⟨(isDiamondGenerating_diamondSeed_iff_isCograph (cycleGraph 4)).mpr
        isCograph_cycleGraph_four,
      (cycleGraph 4).ncard_diamondSeed⟩

/-- Positive true-twin witness on `K₃`: `(⊤ : SimpleGraph (Fin 3)).diamondSeed`
diamond-generates $\mathcal{B}_3$. -/
theorem isDiamondGenerating_diamondSeed_top_fin_three :
    BooleanLattice.IsDiamondGenerating (⊤ : SimpleGraph (Fin 3)).diamondSeed := by
  rw [diamondSeed_top]
  exact BooleanLattice.isDiamondGenerating_topStar (Fin 3)

/-- Negative `5`-cycle witness: `(cycleGraph 5).diamondSeed` fails to diamond-generate
$\mathcal{B}_5$. -/
theorem not_isDiamondGenerating_diamondSeed_cycleGraph_five :
    ¬ BooleanLattice.IsDiamondGenerating (cycleGraph 5).diamondSeed := by
  rw [isDiamondGenerating_diamondSeed_iff_isCograph]
  exact not_isCograph_cycleGraph_five

/-- Sharpness witness for the symmetry requirement in : the `2`-edge seed
`{botEdge 0, topEdge 1}` in $\mathcal{B}_2$ hits every coordinate direction and has minimum
cardinality `2`, yet is diamond-closed and does not diamond-generate $\mathcal{B}_2$. -/
theorem not_isDiamondGenerating_asymSeed_fin_two :
    let S : Set (BooleanLattice.CoverEdge (Fin 2)) :=
      {BooleanLattice.CoverEdge.botEdge 0, BooleanLattice.CoverEdge.topEdge 1}
    BooleanLattice.CoverEdge.dir '' S = Set.univ ∧
      S.ncard = Nat.card (Fin 2) ∧
      ¬ BooleanLattice.IsDiamondGenerating S := by
  let S : Set (BooleanLattice.CoverEdge (Fin 2)) :=
    {BooleanLattice.CoverEdge.botEdge 0, BooleanLattice.CoverEdge.topEdge 1}
  have hdir : BooleanLattice.CoverEdge.dir '' S = Set.univ := by
    refine eq_univ_of_forall fun i ↦ ?_
    fin_cases i
    · exact ⟨BooleanLattice.CoverEdge.botEdge 0, mem_insert _ _, rfl⟩
    · exact ⟨BooleanLattice.CoverEdge.topEdge 1, Or.inr rfl, rfl⟩
  have hne : BooleanLattice.CoverEdge.botEdge (0 : Fin 2) ≠
      BooleanLattice.CoverEdge.topEdge (1 : Fin 2) := fun h ↦ by
    have hd : (0 : Fin 2) = 1 := congrArg BooleanLattice.CoverEdge.dir h
    exact absurd hd (by decide)
  have hcard : S.ncard = Nat.card (Fin 2) := by
    change ({BooleanLattice.CoverEdge.botEdge 0,
      BooleanLattice.CoverEdge.topEdge 1} : Set (BooleanLattice.CoverEdge (Fin 2))).ncard =
      Nat.card (Fin 2)
    rw [Set.ncard_pair hne, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hclosed : BooleanLattice.IsDiamondClosed S := by
    intro d htrig
    exfalso
    rcases htrig with hL | hU
    · have h1 := hL d.lowerFst_mem_lowerHalf
      have h2 := hL d.lowerSnd_mem_lowerHalf
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact d.ne (congrArg BooleanLattice.CoverEdge.dir (h1.trans h2.symm))
      · have hbase : (∅ : Set (Fin 2)) = ({1}ᶜ : Set (Fin 2)) := by
          have hb1 : d.base = ∅ := congrArg BooleanLattice.CoverEdge.base h1
          have hb2 : d.base = ({1}ᶜ : Set (Fin 2)) :=
            congrArg BooleanLattice.CoverEdge.base h2
          exact hb1.symm.trans hb2
        have hmem : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hbase.symm ▸ (by decide : (0 : Fin 2) ≠ 1)
        exact hmem
      · have hbase : (∅ : Set (Fin 2)) = ({1}ᶜ : Set (Fin 2)) := by
          have hb1 : d.base = ∅ := congrArg BooleanLattice.CoverEdge.base h2
          have hb2 : d.base = ({1}ᶜ : Set (Fin 2)) :=
            congrArg BooleanLattice.CoverEdge.base h1
          exact hb1.symm.trans hb2
        have hmem : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hbase.symm ▸ (by decide : (0 : Fin 2) ≠ 1)
        exact hmem
      · exact d.ne (congrArg BooleanLattice.CoverEdge.dir (h1.trans h2.symm))
    · have h1 := hU d.upperFst_mem_upperHalf
      have h2 := hU d.upperSnd_mem_upperHalf
      have hn1 : d.upperFst ≠ BooleanLattice.CoverEdge.botEdge 0 := fun h ↦ by
        have hb : insert d.snd d.base = ∅ := congrArg BooleanLattice.CoverEdge.base h
        have hm : d.snd ∈ (∅ : Set (Fin 2)) := hb ▸ mem_insert d.snd d.base
        exact hm
      have hn2 : d.upperSnd ≠ BooleanLattice.CoverEdge.botEdge 0 := fun h ↦ by
        have hb : insert d.fst d.base = ∅ := congrArg BooleanLattice.CoverEdge.base h
        have hm : d.fst ∈ (∅ : Set (Fin 2)) := hb ▸ mem_insert d.fst d.base
        exact hm
      rcases h1 with h1 | h1
      · exact hn1 h1
      · rcases h2 with h2 | h2
        · exact hn2 h2
        · exact d.ne (congrArg BooleanLattice.CoverEdge.dir (h1.trans h2.symm))
  have hngen : ¬ BooleanLattice.IsDiamondGenerating S := fun hgen ↦ by
    have hcl : BooleanLattice.diamondClosure S = S :=
      BooleanLattice.diamondClosure_eq_self_of_isDiamondClosed hclosed
    have hmem : BooleanLattice.CoverEdge.botEdge (1 : Fin 2) ∈ S := by
      rw [← hcl, BooleanLattice.isDiamondGenerating_iff.mp hgen]
      exact mem_univ _
    rcases hmem with h1 | h2
    · exact absurd (congrArg BooleanLattice.CoverEdge.dir h1) (by decide)
    · have hb : (∅ : Set (Fin 2)) = ({1}ᶜ : Set (Fin 2)) :=
        congrArg BooleanLattice.CoverEdge.base h2
      have hm : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hb.symm ▸ (by decide : (0 : Fin 2) ≠ 1)
      exact hm
  exact ⟨hdir, hcard, hngen⟩

end Witnesses

end SimpleGraph
