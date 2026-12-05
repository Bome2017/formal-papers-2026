module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, "Dynamic $(Δ+ 1)$
   Vertex Coloring", arXiv:2601.07566, https://arxiv.org/abs/2601.07566. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_07566/README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2601_07566.AdaptiveSparse
public import Papers.arxiv_2601_07566.Preliminaries
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Positivity

/-!
# Adaptive-Adversary Dynamic $(\Delta + 1)$-Coloring: Dense Almost-Cliques and Augmenting Paths

This module formalizes the dense almost-clique analysis of Section 4 (`sec:adaptive`) of
Noam Benson-Tilsen, *Dynamic $(\Delta + 1)$ Vertex Coloring* (`arXiv:2601.07566`): non-edge
matchings, the bipartite availability graph $\mathcal{H}$, heavy vs. light color classification,
existence of matchings avoiding heavy colors via Hall's Marriage Theorem, small almost-clique
random sampling, length-5 augmenting path recoloring, and unconditional non-vacuity witnesses.

## Main definitions

- `Papers.arxiv_2601_07566.NonEdgeMatching`: matching of pairwise vertex-disjoint non-edges
  inside an almost-clique $C_i$.
- `Papers.arxiv_2601_07566.availColors`: bipartite availability neighborhood in $\mathcal{H}$.
- `Papers.arxiv_2601_07566.externalBlockingEdges`, `heavyColors`, `lightColors`, and
  `lightAvailColors`: heavy/light color partition and light availability graph.
- `Papers.arxiv_2601_07566.unusedInClique`: unused colors inside an almost-clique.
- `Papers.arxiv_2601_07566.augmentFive`: length-5 augmenting path recoloring on three vertices.

## Main results

- `Papers.arxiv_2601_07566.coloringOfNonEdgeAndBipartiteMatching_valid`: combining a non-edge
  matching with a bipartite availability matching yields a proper coloring.
- `Papers.arxiv_2601_07566.card_heavyColors_le`: double-counting bound
  $\tau \cdot |\mathrm{Heavy}| \le |C| \cdot E$.
- `Papers.arxiv_2601_07566.exists_lightColor_matching`: Hall's Marriage Theorem guarantees a
  matching of remaining vertices into light available colors.
- `Papers.arxiv_2601_07566.smallClique_sample_conflictProb_le`: conflict probability bound for
  uniform random sampling from `unusedInClique`.
- `Papers.arxiv_2601_07566.augmentFive_valid` and `augmentFive_recolorCount_le_three`:
  correctness and $\le 3$ recoloring bound for length-5 augmenting paths.
- `Papers.arxiv_2601_07566.witness_adaptiveColoring`: unconditional non-vacuity witness
  instantiating `HSSDecomposition`, `InvAllColors`, positive expected one-shot surplus, and
  Hall's light-color matching on $K_4 \sqcup P_3$.
-/

public section

namespace Papers.arxiv_2601_07566

open scoped Finset

variable {V : Type*} {κ : Type*}

/-! ### Non-Edge Matchings and Bipartite Availability Graph $\mathcal{H}$ -/

/-- A matching of `m` pairwise vertex-disjoint non-edges inside an almost-clique `C`
(`arXiv:2601.07566`, Section 4). -/
@[ext]
structure NonEdgeMatching (G : SimpleGraph V) (C : Finset V) (m : ℕ) where
  /-- First endpoint of each matched non-edge. -/
  fst : Fin m → V
  /-- Second endpoint of each matched non-edge. -/
  snd : Fin m → V
  /-- First endpoints lie in `C`. -/
  fst_mem : ∀ i : Fin m, fst i ∈ C
  /-- Second endpoints lie in `C`. -/
  snd_mem : ∀ i : Fin m, snd i ∈ C
  /-- Matched pairs are non-adjacent in `G`. -/
  nonadj : ∀ i : Fin m, ¬ G.Adj (fst i) (snd i)
  /-- Matched pairs consist of distinct vertices. -/
  fst_ne_snd : ∀ i : Fin m, fst i ≠ snd i
  /-- First endpoints are pairwise distinct. -/
  fst_inj : Function.Injective fst
  /-- Second endpoints are pairwise distinct. -/
  snd_inj : Function.Injective snd
  /-- First and second endpoint sets are disjoint. -/
  disjoint_ends : ∀ i j : Fin m, fst i ≠ snd j

/-- The set of `2m` vertices covered by a `NonEdgeMatching`. -/
def NonEdgeMatching.matchedVertices [DecidableEq V] {G : SimpleGraph V} {C : Finset V} {m : ℕ}
    (M : NonEdgeMatching G C m) : Finset V :=
  Finset.univ.image M.fst ∪ Finset.univ.image M.snd

lemma NonEdgeMatching.matchedVertices_subset [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    {m : ℕ} (M : NonEdgeMatching G C m) :
    M.matchedVertices ⊆ C := by
  intro u hu
  rcases Finset.mem_union.mp hu with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    exact M.fst_mem i
  · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
    exact M.snd_mem i

lemma NonEdgeMatching.card_matchedVertices [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    {m : ℕ} (M : NonEdgeMatching G C m) :
    #M.matchedVertices = 2 * m := by
  have hdisj : Disjoint (Finset.univ.image M.fst) (Finset.univ.image M.snd) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨j, _, hj⟩
    exact M.disjoint_ends i j hj.symm
  rw [NonEdgeMatching.matchedVertices, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ M.fst_inj, Finset.card_image_of_injective _ M.snd_inj,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- The bipartite availability neighborhood of `v ∈ C` in $\mathcal{H}$ (`arXiv:2601.07566`,
Section 4): colors `c ∈ remColors` not assigned by `χExt` to any external neighbor of `v`
outside `C`. -/
def availColors [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χExt : V → κ)
    (remColors : Finset κ) (v : V) : Finset κ :=
  remColors.filter fun c ↦ ∀ w ∈ G.neighborFinset v \ C, χExt w ≠ c

lemma mem_availColors_iff [Fintype V] [DecidableEq V] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {χExt : V → κ}
    {remColors : Finset κ} {v : V} {c : κ} :
    c ∈ availColors G C χExt remColors v ↔
      c ∈ remColors ∧ ∀ w ∈ G.neighborFinset v \ C, χExt w ≠ c := by
  simp [availColors]

/-- Combining a non-edge matching `M` on almost-clique `C` (assigning each matched non-edge pair
an identical color avoiding external conflicts) with a matching `f` on the remaining vertices
`C \ M.matchedVertices` in the bipartite availability graph $\mathcal{H}$ produces a proper
coloring of `G` agreeing with `χExt` on `V \ C` (`arXiv:2601.07566`, Section 4). -/
theorem coloringOfNonEdgeAndBipartiteMatching_valid [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) {m : ℕ}
    (M : NonEdgeMatching G C m) (χExt : V → κ)
    (hExt : ∀ ⦃u w : V⦄, G.Adj u w → u ∉ C → w ∉ C → χExt u ≠ χExt w)
    (matchedColor : Fin m → κ) (hmInj : Function.Injective matchedColor)
    (hmExt : ∀ i : Fin m,
      (∀ w ∈ G.neighborFinset (M.fst i) \ C, χExt w ≠ matchedColor i) ∧
      (∀ w ∈ G.neighborFinset (M.snd i) \ C, χExt w ≠ matchedColor i))
    (remColors : Finset κ) (hdisj_col : Disjoint (Finset.univ.image matchedColor) remColors)
    (f : {v : V // v ∈ C \ M.matchedVertices} → κ) (hfInj : Function.Injective f)
    (hfAvail : ∀ x, f x ∈ availColors G C χExt remColors x.1) :
    ∃ χ : V → κ, IsProperColoring G χ ∧ ∀ u : V, u ∉ C → χ u = χExt u := by
  classical
  let χ : V → κ := fun u ↦
    if huC : u ∈ C then
      if h1 : ∃ i : Fin m, M.fst i = u then
        matchedColor h1.choose
      else if h2 : ∃ i : Fin m, M.snd i = u then
        matchedColor h2.choose
      else
        f ⟨u, Finset.mem_sdiff.mpr ⟨huC, by
          intro hm
          rcases Finset.mem_union.mp hm with hmf | hms
          · rcases Finset.mem_image.mp hmf with ⟨i, _, hi⟩
            exact h1 ⟨i, hi⟩
          · rcases Finset.mem_image.mp hms with ⟨i, _, hi⟩
            exact h2 ⟨i, hi⟩⟩⟩
    else
      χExt u
  have hχ_out : ∀ u, u ∉ C → χ u = χExt u := fun u hu ↦ by simp [χ, hu]
  have hχ_fst : ∀ i : Fin m, χ (M.fst i) = matchedColor i := fun i ↦ by
    have hmem : M.fst i ∈ C := M.fst_mem i
    have hex : ∃ j : Fin m, M.fst j = M.fst i := ⟨i, rfl⟩
    simp only [χ, hmem, ↓reduceDIte, hex]
    congr 1
    exact M.fst_inj hex.choose_spec
  have hχ_snd : ∀ i : Fin m, χ (M.snd i) = matchedColor i := fun i ↦ by
    have hmem : M.snd i ∈ C := M.snd_mem i
    have hnof : ¬ ∃ j : Fin m, M.fst j = M.snd i := by
      rintro ⟨j, hj⟩
      exact M.disjoint_ends j i hj
    have hex : ∃ j : Fin m, M.snd j = M.snd i := ⟨i, rfl⟩
    simp only [χ, hmem, ↓reduceDIte, hnof, hex]
    congr 1
    exact M.snd_inj hex.choose_spec
  have hχ_rem : ∀ (x : {v : V // v ∈ C \ M.matchedVertices}), χ x.1 = f x := by
    intro x
    have hxC : x.1 ∈ C := (Finset.mem_sdiff.mp x.2).1
    have hxM : x.1 ∉ M.matchedVertices := (Finset.mem_sdiff.mp x.2).2
    have hnof : ¬ ∃ j : Fin m, M.fst j = x.1 := by
      rintro ⟨j, hj⟩
      exact hxM (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
    have hnos : ¬ ∃ j : Fin m, M.snd j = x.1 := by
      rintro ⟨j, hj⟩
      exact hxM (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
    simp only [χ, hxC, ↓reduceDIte, hnof, hnos]
  have hnot_eq_in_out : ∀ u w, G.Adj u w → u ∈ C → w ∉ C → χ u ≠ χ w := by
    intro u w huw huC hwC
    rw [hχ_out w hwC]
    have hw_ext : w ∈ G.neighborFinset u \ C :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwC⟩
    by_cases huM : u ∈ M.matchedVertices
    · rcases Finset.mem_union.mp huM with hmf | hms
      · rcases Finset.mem_image.mp hmf with ⟨i, _, rfl⟩
        rw [hχ_fst i]
        exact Ne.symm ((hmExt i).1 w hw_ext)
      · rcases Finset.mem_image.mp hms with ⟨i, _, rfl⟩
        rw [hχ_snd i]
        exact Ne.symm ((hmExt i).2 w hw_ext)
    · let x : {v : V // v ∈ C \ M.matchedVertices} := ⟨u, Finset.mem_sdiff.mpr ⟨huC, huM⟩⟩
      rw [hχ_rem x]
      exact Ne.symm ((mem_availColors_iff.mp (hfAvail x)).2 w hw_ext)
  refine ⟨χ, IsProperColoring.of_forall fun u w huw ↦ ?_, hχ_out⟩
  by_cases huC : u ∈ C
  · by_cases hwC : w ∈ C
    · by_cases huM : u ∈ M.matchedVertices
      · by_cases hwM : w ∈ M.matchedVertices
        · rcases Finset.mem_union.mp huM with huf | hus
          · rcases Finset.mem_image.mp huf with ⟨i, _, rfl⟩
            rw [hχ_fst i]
            rcases Finset.mem_union.mp hwM with hwf | hws
            · rcases Finset.mem_image.mp hwf with ⟨j, _, rfl⟩
              rw [hχ_fst j]
              intro heq
              have hij : i = j := hmInj heq
              subst hij
              exact huw.ne rfl
            · rcases Finset.mem_image.mp hws with ⟨j, _, rfl⟩
              rw [hχ_snd j]
              intro heq
              have hij : i = j := hmInj heq
              subst hij
              exact M.nonadj i huw
          · rcases Finset.mem_image.mp hus with ⟨i, _, rfl⟩
            rw [hχ_snd i]
            rcases Finset.mem_union.mp hwM with hwf | hws
            · rcases Finset.mem_image.mp hwf with ⟨j, _, rfl⟩
              rw [hχ_fst j]
              intro heq
              have hij : i = j := hmInj heq
              subst hij
              exact M.nonadj i huw.symm
            · rcases Finset.mem_image.mp hws with ⟨j, _, rfl⟩
              rw [hχ_snd j]
              intro heq
              have hij : i = j := hmInj heq
              subst hij
              exact huw.ne rfl
        · let y : {v : V // v ∈ C \ M.matchedVertices} := ⟨w, Finset.mem_sdiff.mpr ⟨hwC, hwM⟩⟩
          rw [hχ_rem y]
          have hy_rem : f y ∈ remColors := (mem_availColors_iff.mp (hfAvail y)).1
          rcases Finset.mem_union.mp huM with huf | hus
          · rcases Finset.mem_image.mp huf with ⟨i, _, rfl⟩
            rw [hχ_fst i]
            intro heq
            exact Finset.disjoint_left.mp hdisj_col
              (Finset.mem_image_of_mem matchedColor (Finset.mem_univ i)) (heq ▸ hy_rem)
          · rcases Finset.mem_image.mp hus with ⟨i, _, rfl⟩
            rw [hχ_snd i]
            intro heq
            exact Finset.disjoint_left.mp hdisj_col
              (Finset.mem_image_of_mem matchedColor (Finset.mem_univ i)) (heq ▸ hy_rem)
      · let x : {v : V // v ∈ C \ M.matchedVertices} := ⟨u, Finset.mem_sdiff.mpr ⟨huC, huM⟩⟩
        rw [hχ_rem x]
        have hx_rem : f x ∈ remColors := (mem_availColors_iff.mp (hfAvail x)).1
        by_cases hwM : w ∈ M.matchedVertices
        · rcases Finset.mem_union.mp hwM with hwf | hws
          · rcases Finset.mem_image.mp hwf with ⟨j, _, rfl⟩
            rw [hχ_fst j]
            intro heq
            exact Finset.disjoint_left.mp hdisj_col
              (Finset.mem_image_of_mem matchedColor (Finset.mem_univ j)) (heq ▸ hx_rem)
          · rcases Finset.mem_image.mp hws with ⟨j, _, rfl⟩
            rw [hχ_snd j]
            intro heq
            exact Finset.disjoint_left.mp hdisj_col
              (Finset.mem_image_of_mem matchedColor (Finset.mem_univ j)) (heq ▸ hx_rem)
        · let y : {v : V // v ∈ C \ M.matchedVertices} := ⟨w, Finset.mem_sdiff.mpr ⟨hwC, hwM⟩⟩
          rw [hχ_rem y]
          intro heq
          have hxy : x = y := hfInj heq
          exact huw.ne (congrArg Subtype.val hxy)
    · exact hnot_eq_in_out u w huw huC hwC
  · by_cases hwC : w ∈ C
    · exact Ne.symm (hnot_eq_in_out w u huw.symm hwC huC)
    · rw [hχ_out u huC, hχ_out w hwC]
      exact hExt huw huC hwC

/-! ### Heavy and Light Colors and Hall's Marriage Theorem -/

/-- External edges $(a, b)$ leaving almost-clique `C` ($a \in C, b \notin C$) whose external
endpoint $b$ has color `c` (blocking color `c` at `a`). -/
def externalBlockingEdges [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χ : V → κ) (c : κ) :
    Finset (V × V) :=
  (C ×ˢ (Finset.univ \ C)).filter fun p ↦ G.Adj p.1 p.2 ∧ χ p.2 = c

/-- Heavy colors in almost-clique `C` (`arXiv:2601.07566`, Section 4): colors appearing on at
least `τ` external edges leaving `C`. -/
def heavyColors [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χ : V → κ) (τ : ℕ) : Finset κ :=
  Finset.univ.filter fun c ↦ τ ≤ #(externalBlockingEdges G C χ c)

/-- Light colors in almost-clique `C`: colors that are not heavy (strictly fewer than `τ`
external blocking edges). -/
def lightColors [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χ : V → κ) (τ : ℕ) : Finset κ :=
  Finset.univ \ heavyColors G C χ τ

lemma mem_heavyColors_iff [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {χ : V → κ} {τ : ℕ} {c : κ} :
    c ∈ heavyColors G C χ τ ↔ τ ≤ #(externalBlockingEdges G C χ c) := by
  simp [heavyColors]

lemma mem_lightColors_iff [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {χ : V → κ} {τ : ℕ} {c : κ} :
    c ∈ lightColors G C χ τ ↔ #(externalBlockingEdges G C χ c) < τ := by
  simp [lightColors, heavyColors]

/-- Double-counting bound on heavy colors (`arXiv:2601.07566`, Section 4): if every vertex in `C`
has at most `E` external neighbors outside `C`, then $\tau \cdot |\mathrm{Heavy}| \le |C| \cdot E$.
In an HSS almost-clique with $|C| \le (1 + \epsilon)\Delta$ and $E \le \epsilon\Delta$, setting
$\tau = \Omega(\Delta)$ gives at most $O(\epsilon\Delta)$ heavy colors. -/
theorem card_heavyColors_le [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χ : V → κ) (τ E : ℕ)
    (hext : ∀ v ∈ C, #(G.neighborFinset v \ C) ≤ E) :
    τ * #(heavyColors G C χ τ) ≤ #C * E := by
  classical
  let extAll : Finset (V × V) := (C ×ˢ (Finset.univ \ C)).filter fun p ↦ G.Adj p.1 p.2
  have h1 : τ * #(heavyColors G C χ τ) ≤
      ∑ c ∈ heavyColors G C χ τ, #(externalBlockingEdges G C χ c) := by
    calc
      τ * #(heavyColors G C χ τ) = ∑ _c ∈ heavyColors G C χ τ, τ := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ heavyColors G C χ τ, #(externalBlockingEdges G C χ c) :=
        Finset.sum_le_sum fun c hc ↦ mem_heavyColors_iff.mp hc
  have h2 : ∑ c ∈ heavyColors G C χ τ, #(externalBlockingEdges G C χ c) ≤ #extAll := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨c, _, hpc⟩
      simp only [externalBlockingEdges, extAll, Finset.mem_filter] at hpc ⊢
      exact ⟨hpc.1, hpc.2.1⟩
    · intro c₁ _ c₂ _ hne
      change Disjoint (externalBlockingEdges G C χ c₁) (externalBlockingEdges G C χ c₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [externalBlockingEdges, Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.2.symm.trans hp₂.2.2)
  have h3 : #extAll ≤ #C * E := by
    have hsub : extAll ⊆ C.biUnion fun v ↦ (G.neighborFinset v \ C).image (v, ·) := by
      intro p hp
      simp only [extAll, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      exact Finset.mem_biUnion.mpr ⟨p.1, hp.1.1, Finset.mem_image.mpr
        ⟨p.2, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset p.1 p.2).mpr hp.2, hp.1.2⟩, rfl⟩⟩
    calc
      #extAll ≤ #(C.biUnion fun v ↦ (G.neighborFinset v \ C).image (v, ·)) :=
        Finset.card_le_card hsub
      _ ≤ ∑ v ∈ C, #((G.neighborFinset v \ C).image (v, ·)) := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ C, #(G.neighborFinset v \ C) :=
        Finset.sum_le_sum fun v _ ↦ Finset.card_image_le
      _ ≤ ∑ _v ∈ C, E := Finset.sum_le_sum fun v hv ↦ hext v hv
      _ = #C * E := by rw [Finset.sum_const, smul_eq_mul]
  exact h1.trans (h2.trans h3)

/-- Light available colors for vertex `v ∈ C` in the bipartite availability graph $\mathcal{H}$
after excluding heavy colors (`arXiv:2601.07566`, Section 4). -/
def lightAvailColors [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χ : V → κ)
    (remColors : Finset κ) (τ : ℕ) (v : V) : Finset κ :=
  availColors G C χ remColors v ∩ lightColors G C χ τ

/-- Existence of a perfect matching from remaining vertices `remVerts ⊆ C` into light remaining
colors in $\mathcal{H}$ via Hall's Marriage Theorem (`arXiv:2601.07566`, Section 4): if every
vertex in `remVerts` has at most `E` external neighbors, `remVerts` has no more vertices than
`remColors ∩ lightColors`, and `E + τ ≤ #(remColors ∩ lightColors) + 1`, then Hall's condition
holds and an injective assignment using only light available colors exists. -/
theorem exists_lightColor_matching [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C remVerts : Finset V) (hsub : remVerts ⊆ C)
    (χ : V → κ) (remColors : Finset κ) (τ E : ℕ)
    (hext : ∀ v ∈ remVerts, #(G.neighborFinset v \ C) ≤ E)
    (hsize : #remVerts ≤ #(remColors ∩ lightColors G C χ τ))
    (hgap : E + τ ≤ #(remColors ∩ lightColors G C χ τ) + 1) :
    ∃ f : {v : V // v ∈ remVerts} → κ,
      Function.Injective f ∧ ∀ x, f x ∈ lightAvailColors G C χ remColors τ x.1 := by
  classical
  let L := remColors ∩ lightColors G C χ τ
  let t : {v : V // v ∈ remVerts} → Finset κ := fun x ↦
    lightAvailColors G C χ remColors τ x.1
  refine (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp fun S ↦ ?_
  by_cases hS0 : S = ∅
  · subst hS0; simp
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
    by_cases hsmall : #S < τ
    · rcases hSne with ⟨x, hxS⟩
      have hsub_bi : t x ⊆ S.biUnion t := Finset.subset_biUnion_of_mem t hxS
      have hblock_sub : L \ t x ⊆ (G.neighborFinset x.1 \ C).image χ := by
        intro c hc
        rw [Finset.mem_sdiff] at hc
        have hcL := Finset.mem_inter.mp hc.1
        have hnot : ¬ (∀ w ∈ G.neighborFinset x.1 \ C, χ w ≠ c) := by
          intro hall
          exact hc.2 (Finset.mem_inter.mpr
            ⟨mem_availColors_iff.mpr ⟨hcL.1, hall⟩, hcL.2⟩)
        push Not at hnot
        rcases hnot with ⟨w, hw, hwc⟩
        exact Finset.mem_image.mpr ⟨w, hw, hwc⟩
      have hcard_block : #(L \ t x) ≤ E := by
        calc
          #(L \ t x) ≤ #((G.neighborFinset x.1 \ C).image χ) := Finset.card_le_card hblock_sub
          _ ≤ #(G.neighborFinset x.1 \ C) := Finset.card_image_le
          _ ≤ E := hext x.1 x.2
      have htx_sub_L : t x ⊆ L := by
        intro c hc
        rcases Finset.mem_inter.mp hc with ⟨ha, hl⟩
        exact Finset.mem_inter.mpr ⟨(mem_availColors_iff.mp ha).1, hl⟩
      have htx_add : #(L \ t x) + #(t x) = #L := Finset.card_sdiff_add_card_eq_card htx_sub_L
      have htx_ge : #S ≤ #(t x) := by
        dsimp only [L] at htx_add hcard_block
        omega
      exact htx_ge.trans (Finset.card_le_card hsub_bi)
    · have hlarge : τ ≤ #S := not_lt.mp hsmall
      have hL_sub : L ⊆ S.biUnion t := by
        intro c hcL
        by_contra hnot
        have hlt : #(externalBlockingEdges G C χ c) < τ :=
          mem_lightColors_iff.mp (Finset.mem_inter.mp hcL).2
        have hinj : ∀ x ∈ S, ∃ w ∈ G.neighborFinset x.1 \ C, χ w = c := by
          intro x hxS
          have hc_not_tx : c ∉ t x := fun hctx ↦
            hnot (Finset.mem_biUnion.mpr ⟨x, hxS, hctx⟩)
          have hnot_all : ¬ (∀ w ∈ G.neighborFinset x.1 \ C, χ w ≠ c) := by
            intro hall
            exact hc_not_tx (Finset.mem_inter.mpr
              ⟨mem_availColors_iff.mpr ⟨(Finset.mem_inter.mp hcL).1, hall⟩,
               (Finset.mem_inter.mp hcL).2⟩)
          push Not at hnot_all
          exact hnot_all
        let witness : {x : {v : V // v ∈ remVerts} // x ∈ S} → V × V :=
          fun x ↦ (x.1.1, (hinj x.1 x.2).choose)
        have hmap_sub : S.attach.image witness ⊆ externalBlockingEdges G C χ c := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
          let w : V := (hinj x.1 x.2).choose
          have hw : w ∈ G.neighborFinset x.1.1 \ C ∧ χ w = c := (hinj x.1 x.2).choose_spec
          have hw_sd := Finset.mem_sdiff.mp hw.1
          change (x.1.1, w) ∈ externalBlockingEdges G C χ c
          simp only [externalBlockingEdges, Finset.mem_filter, Finset.mem_product,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨⟨hsub x.1.2, hw_sd.2⟩, (G.mem_neighborFinset x.1.1 w).mp hw_sd.1, hw.2⟩
        have hwinj : Function.Injective witness := fun x y hxy ↦
          Subtype.ext (Subtype.ext (Prod.mk.inj hxy).1)
        have hcard_img : #(S.attach.image witness) = #S := by
          rw [Finset.card_image_of_injective _ hwinj, Finset.card_attach]
        have hS_le : #S ≤ #(externalBlockingEdges G C χ c) := by
          rw [← hcard_img]
          exact Finset.card_le_card hmap_sub
        omega
      have hS_le_rem : #S ≤ #remVerts := by
        calc
          #S ≤ #(Finset.univ : Finset {v : V // v ∈ remVerts}) :=
            Finset.card_le_card (Finset.subset_univ S)
          _ = #remVerts := by rw [Finset.card_univ, Fintype.card_coe]
      exact (hS_le_rem.trans hsize).trans (Finset.card_le_card hL_sub)

/-! ### Small Almost-Cliques and Length-5 Augmenting Paths -/

/-- Colors currently unused inside an almost-clique `C`. -/
def unusedInClique [Fintype κ] [DecidableEq κ] (C : Finset V) (χ : V → κ) : Finset κ :=
  Finset.univ \ C.image χ

/-- If an almost-clique has size `#C < Δ + 1`, then at least `k = Δ + 1 - #C` colors are unused
inside `C`. -/
theorem card_unusedInClique_ge {Δ : ℕ} (C : Finset V) (χ : V → Fin (Δ + 1)) :
    (Δ + 1) - #C ≤ #(unusedInClique C χ) := by
  unfold unusedInClique
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have himg : #(C.image χ) ≤ #C := Finset.card_image_le
  omega

/-- Small almost-clique uniform sampling conflict probability (`arXiv:2601.07566`, Section 4):
picking a uniformly random color `c` from `unusedInClique C χ` conflicts with an external
neighbor of `v ∈ C` with probability at most $|N(v) \setminus C| / |\mathrm{unusedInClique}|$. -/
theorem smallClique_sample_conflictProb_le [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χ : V → Fin (Δ + 1))
    (hne : (unusedInClique C χ).Nonempty) (v : V) :
    ((Cslib.Probability.PMF.uniformOfFinset (unusedInClique C χ) hne).toOuterMeasure
      {c | ∃ w ∈ G.neighborFinset v \ C, χ w = c}).toReal ≤
    (#(G.neighborFinset v \ C) : ℝ) / (#(unusedInClique C χ) : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : ((unusedInClique C χ).filter fun c ↦
      c ∈ ({c | ∃ w ∈ G.neighborFinset v \ C, χ w = c} : Set _)) ⊆
      (G.neighborFinset v \ C).image χ := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rcases hc.2 with ⟨w, hw, rfl⟩
    exact Finset.mem_image_of_mem χ hw
  have hnat : #((unusedInClique C χ).filter fun c ↦
      c ∈ ({c | ∃ w ∈ G.neighborFinset v \ C, χ w = c} : Set _)) ≤ #(G.neighborFinset v \ C) :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  exact_mod_cast hnat

/-- Length-5 augmenting path recoloring in $\mathcal{H}$ (`arXiv:2601.07566`, Section 4):
given three vertices `v₁, v₂, v₃ ∈ C` and three colors `c₁, c₂, c₃`, reassigns
`v₁ ↦ c₁`, `v₂ ↦ c₂`, `v₃ ↦ c₃`. -/
def augmentFive [DecidableEq V] (χ : V → κ) (v₁ v₂ v₃ : V) (c₁ c₂ c₃ : κ) : V → κ :=
  Function.update (Function.update (Function.update χ v₃ c₃) v₂ c₂) v₁ c₁

/-- Correctness of length-5 augmenting path recoloring (`arXiv:2601.07566`, Section 4): if `χ` is
proper off `v₁`, `v₁, v₂, v₃ ∈ C` are distinct, `c₁, c₂, c₃` are distinct colors with `c₁`
available to `v₁`, `c₂` available to `v₂`, `c₃` available to `v₃` (no external conflicts), and
each `cᵢ` is unused on `C \ {v₁, v₂, v₃}`, then `augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃` is a proper
coloring of `G`. -/
theorem augmentFive_valid [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (χ : V → κ)
    (v₁ v₂ v₃ : V) (c₁ c₂ c₃ : κ)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    (hother : ∀ ⦃x y : V⦄, G.Adj x y → x ≠ v₁ → y ≠ v₁ → χ x ≠ χ y)
    (havail₁ : ∀ w ∈ G.neighborFinset v₁ \ C, χ w ≠ c₁)
    (havail₂ : ∀ w ∈ G.neighborFinset v₂ \ C, χ w ≠ c₂)
    (havail₃ : ∀ w ∈ G.neighborFinset v₃ \ C, χ w ≠ c₃)
    (hint₁ : ∀ w ∈ C, w ≠ v₁ → w ≠ v₂ → w ≠ v₃ → χ w ≠ c₁)
    (hint₂ : ∀ w ∈ C, w ≠ v₁ → w ≠ v₂ → w ≠ v₃ → χ w ≠ c₂)
    (hint₃ : ∀ w ∈ C, w ≠ v₁ → w ≠ v₂ → w ≠ v₃ → χ w ≠ c₃) :
    IsProperColoring G (augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃) := by
  have hval₁ : augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃ v₁ = c₁ := by simp [augmentFive]
  have hval₂ : augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃ v₂ = c₂ := by simp [augmentFive, h12.symm]
  have hval₃ : augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃ v₃ = c₃ := by
    simp [augmentFive, h13.symm, h23.symm]
  have hval_other : ∀ u, u ≠ v₁ → u ≠ v₂ → u ≠ v₃ →
      augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃ u = χ u := fun u h1 h2 h3 ↦ by
    simp [augmentFive, h1, h2, h3]
  have havoid₁ : ∀ w, G.Adj v₁ w → w ≠ v₁ → w ≠ v₂ → w ≠ v₃ → χ w ≠ c₁ := by
    intro w hvw hw1 hw2 hw3
    by_cases hwC : w ∈ C
    · exact hint₁ w hwC hw1 hw2 hw3
    · exact havail₁ w (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v₁ w).mpr hvw, hwC⟩)
  have havoid₂ : ∀ w, G.Adj v₂ w → w ≠ v₁ → w ≠ v₂ → w ≠ v₃ → χ w ≠ c₂ := by
    intro w hvw hw1 hw2 hw3
    by_cases hwC : w ∈ C
    · exact hint₂ w hwC hw1 hw2 hw3
    · exact havail₂ w (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v₂ w).mpr hvw, hwC⟩)
  have havoid₃ : ∀ w, G.Adj v₃ w → w ≠ v₁ → w ≠ v₂ → w ≠ v₃ → χ w ≠ c₃ := by
    intro w hvw hw1 hw2 hw3
    by_cases hwC : w ∈ C
    · exact hint₃ w hwC hw1 hw2 hw3
    · exact havail₃ w (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v₃ w).mpr hvw, hwC⟩)
  refine IsProperColoring.of_forall fun x y hxy ↦ ?_
  by_cases hx1 : x = v₁
  · subst hx1; rw [hval₁]
    by_cases hy1 : y = x
    · exact absurd hy1 hxy.ne.symm
    · by_cases hy2 : y = v₂
      · subst hy2; rw [hval₂]; exact hc12
      · by_cases hy3 : y = v₃
        · subst hy3; rw [hval₃]; exact hc13
        · rw [hval_other y hy1 hy2 hy3]
          exact Ne.symm (havoid₁ y hxy hy1 hy2 hy3)
  · by_cases hx2 : x = v₂
    · subst hx2; rw [hval₂]
      by_cases hy1 : y = v₁
      · subst hy1; rw [hval₁]; exact hc12.symm
      · by_cases hy2 : y = x
        · exact absurd hy2 hxy.ne.symm
        · by_cases hy3 : y = v₃
          · subst hy3; rw [hval₃]; exact hc23
          · rw [hval_other y hy1 hy2 hy3]
            exact Ne.symm (havoid₂ y hxy hy1 hy2 hy3)
    · by_cases hx3 : x = v₃
      · subst hx3; rw [hval₃]
        by_cases hy1 : y = v₁
        · subst hy1; rw [hval₁]; exact hc13.symm
        · by_cases hy2 : y = v₂
          · subst hy2; rw [hval₂]; exact hc23.symm
          · by_cases hy3 : y = x
            · exact absurd hy3 hxy.ne.symm
            · rw [hval_other y hy1 hy2 hy3]
              exact Ne.symm (havoid₃ y hxy hy1 hy2 hy3)
      · rw [hval_other x hx1 hx2 hx3]
        by_cases hy1 : y = v₁
        · subst hy1; rw [hval₁]
          exact havoid₁ x hxy.symm hx1 hx2 hx3
        · by_cases hy2 : y = v₂
          · subst hy2; rw [hval₂]
            exact havoid₂ x hxy.symm hx1 hx2 hx3
          · by_cases hy3 : y = v₃
            · subst hy3; rw [hval₃]
              exact havoid₃ x hxy.symm hx1 hx2 hx3
            · rw [hval_other y hy1 hy2 hy3]
              exact hother hxy hx1 hy1

/-- Length-5 augmenting path recoloring changes the color of at most 3 vertices. -/
theorem augmentFive_recolorCount_le_three [Fintype V] [DecidableEq V] [DecidableEq κ]
    (χ : V → κ) (v₁ v₂ v₃ : V) (c₁ c₂ c₃ : κ) :
    #(Finset.univ.filter fun u ↦ augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃ u ≠ χ u) ≤ 3 := by
  have hsub : (Finset.univ.filter fun u ↦ augmentFive χ v₁ v₂ v₃ c₁ c₂ c₃ u ≠ χ u) ⊆
      ({v₁, v₂, v₃} : Finset V) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hu.2 (by simp [augmentFive, hnot.1, hnot.2.1, hnot.2.2])
  have hcard : #({v₁, v₂, v₃} : Finset V) ≤ 3 := by
    calc
      #({v₁, v₂, v₃} : Finset V) ≤ 1 + #({v₂, v₃} : Finset V) := by
        simpa [add_comm] using Finset.card_insert_le v₁ ({v₂, v₃} : Finset V)
      _ ≤ 1 + (1 + #({v₃} : Finset V)) := by
        gcongr
        simpa [add_comm] using Finset.card_insert_le v₂ ({v₃} : Finset V)
      _ = 3 := by simp
  exact (Finset.card_le_card hsub).trans hcard

/-! ### Unconditional Non-Vacuity Witness -/

/-- Unconditional non-vacuity witness for Section 4 (`AdaptiveSparse` and `AdaptiveDense`):
constructs a 7-vertex graph $G = K_4 \sqcup P_3$ (`Δ = 3`, `ε = 1/3`) admitting a nontrivial
`HSSDecomposition` (nonempty sparse part `V_S = {4, 5, 6}` and nonempty almost-clique
`C₀ = {0, 1, 2, 3}`), satisfying `InvAllColors χ 2`, achieving positive expected one-shot
surplus on sparse vertex `5`, and satisfying Hall's light-color matching hypotheses on `C₀`. -/
theorem witness_adaptiveColoring :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj)
      (D : HSSDecomposition G 3 (1 / 3) 1) (χ : Fin 7 → Fin 4),
      D.sparse.Nonempty ∧
      (D.clique 0).Nonempty ∧
      IsProperColoring G χ ∧
      InvAllColors χ 2 ∧
      0 < oneShotExpectedSurplus G 3 5 ∧
      (∃ f : {v : Fin 7 // v ∈ D.clique 0} → Fin 4,
        Function.Injective f ∧
        ∀ x, f x ∈ lightAvailColors G (D.clique 0) χ Finset.univ 1 x.1) := by
  let G : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun a b ↦
    (a.val < 4 ∧ b.val < 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6)
  let S : Finset (Fin 7) := {4, 5, 6}
  let C0 : Finset (Fin 7) := {0, 1, 2, 3}
  have hsparse : ∀ v ∈ S, IsSparseVertex G 3 (1 / 3) v := by
    intro v hv
    have htri : ∀ a b : Fin 7, G.Adj v a → G.Adj v b → ¬ G.Adj a b := by
      fin_cases v <;> simp [S] at hv <;> decide
    have hempty : nbrEdgePairs G v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases (mem_nbrEdgePairs_iff.mp hp) with ⟨hsub, _, a, ha, b, hb, hab⟩
      exact htri a b ((G.mem_neighborFinset v a).mp (hsub ha))
        ((G.mem_neighborFinset v b).mp (hsub hb)) hab
    rw [isSparseVertex_iff, hempty, Finset.card_empty]
    norm_num
  have hint : ∀ v ∈ C0, (#C0 : ℝ) - (#(G.neighborFinset v ∩ C0) : ℝ) ≤ (1 / 3 : ℝ) * (3 : ℕ) := by
    intro v hv
    have hC0 : #C0 = 4 := by decide
    have hdeg : #(G.neighborFinset v ∩ C0) = 3 := by
      fin_cases v <;> simp [C0] at hv <;> decide
    rw [hC0, hdeg]
    norm_num
  have hext : ∀ v ∈ C0, (#(G.neighborFinset v \ C0) : ℝ) ≤ (1 / 3 : ℝ) * (3 : ℕ) := by
    intro v hv
    have h0 : #(G.neighborFinset v \ C0) = 0 := by
      fin_cases v <;> simp [C0] at hv <;> decide
    rw [h0]
    norm_num
  let D : HSSDecomposition G 3 (1 / 3) 1 :=
    { sparse := S
      clique := fun _ ↦ C0
      hε := by norm_num
      sparse_spec := hsparse
      disjoint_sparse_clique := fun _ ↦ by decide
      pairwise_disjoint_cliques := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
      cover := by decide
      clique_card_ge := fun _ ↦ by
        have hC0 : #C0 = 4 := by decide
        rw [hC0]; norm_num
      clique_card_le := fun _ ↦ by
        have hC0 : #C0 = 4 := by decide
        rw [hC0]; norm_num
      internal_missing_le := fun _ v hv ↦ hint v hv
      external_deg_le := fun _ v hv ↦ hext v hv }
  let χ : Fin 7 → Fin 4 := fun u ↦ ⟨u.val % 4, Nat.mod_lt _ (by omega)⟩
  have hdeg : ∀ u : Fin 7, G.degree u ≤ 3 := by decide
  have hsurp := oneShot_expected_surplus_linear_ge G (by omega : 2 ≤ 3) hdeg 5
    (hsparse 5 (by decide))
  have hsurp_pos : 0 < oneShotExpectedSurplus G 3 5 :=
    lt_of_lt_of_le (by positivity) hsurp
  have hext0 : ∀ v ∈ C0, #(G.neighborFinset v \ C0) ≤ 0 := by
    intro v hv
    fin_cases v <;> simp [C0] at hv <;> decide
  have hlight : (Finset.univ : Finset (Fin 4)) ∩ lightColors G C0 χ 1 = Finset.univ := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_univ, true_and, mem_lightColors_iff]
    have h0 : #(externalBlockingEdges G C0 χ c) = 0 := by
      fin_cases c <;> decide
    simp [h0]
  have hhall := exists_lightColor_matching G C0 C0 (Finset.Subset.refl C0) χ Finset.univ 1 0 hext0
    (by rw [hlight]; decide) (by rw [hlight]; decide)
  refine ⟨G, inferInstance, D, χ, ⟨5, by simp [D, S]⟩, ⟨0, by simp [D, C0]⟩, ?_, ?_,
    hsurp_pos, hhall⟩
  · refine IsProperColoring.of_forall fun u w huw ↦ ?_
    revert u w huw
    decide
  · rw [invAllColors_iff]
    intro c
    have hsub : colorClass χ c ⊆ Finset.univ.filter fun u : Fin 7 ↦ χ u = c := fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, mem_colorClass_iff.mp hu⟩
    have hle : #(Finset.univ.filter fun u : Fin 7 ↦ χ u = c) ≤ 2 := by
      fin_cases c <;> decide
    exact (Finset.card_le_card hsub).trans hle

end Papers.arxiv_2601_07566
