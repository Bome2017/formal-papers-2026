module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Mukherjee, Sagnik Chatterjee, Alhad
   Sethi, "Perfect Secret Key Generation for a class of Hypergraphical Sources",
   arXiv:2601.10697 (v3), https://arxiv.org/abs/2601.10697. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Order
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Star Hypergraphs, Projections, and Hamiltonian Packings

This file formalizes the combinatorial and graph-theoretic foundations of Sections III and IV and
Appendices B and C of Manuj Mukherjee, Sagnik Chatterjee, and Alhad Sethi,
*"Perfect Secret Key Generation for a Class of Hypergraphical Sources"* (`arXiv:2601.10697v3`):
1. Complete $t$-uniform hypergraphs (`completeUniformEdges`), star hypergraphs (`starEdges`,
   `completeStarEdges`, Definition 2), and blocklength-$t$ star decomposition (`starPackingPiece`,
   Lemma 4).
2. Star projections (`projectedEdges`, Definition 3), Hamiltonian cycles (`cycleEdgeSet`),
   cycle-inducing 3-uniform hypergraphs (`IsCycleInducing3Uniform`, Definition 4), Hamiltonian
   packings and decompositions (`IsHamiltonianPacking`, `IsHamiltonianDecomposition`, Definition 5),
   and cycle lifting (`liftedCycleEdges`).
3. Figures 1 & 2 (`fig1LiteralCycles`, `fig1RepairedCycles`, `fig2Cycles`), Walecki's odd-$q$
   decomposition (`exists_hamiltonianDecomposition_complete_odd`), and the even-$q$ 2-copy
   decomposition (`exists_hamiltonianDecomposition_two_copies_complete_even`).
4. Hollow 3D Kite hypergraphs (`hollowKiteEdges`), complete bipartite graphs
   (`completeBipartiteEdges`), and $K_{2r,2r}$ Hamiltonian decomposition
   (`exists_hamiltonianDecomposition_completeBipartite`).

## Formalization notes

In Figure 1(c) (`fig:K4-final`, line 505), literal Cycle 3 `(1)--(4)--(2)--(3)--(1)` is the reverse
of Cycle 2 `(1)--(3)--(2)--(4)--(1)` (`fig1_literal_cycle3_edgeSet_eq_cycle2`,
`not_isHamiltonianDecomposition_fig1_literal`). Swapping vertices 2 and 4 yields
`(1)--(2)--(4)--(3)--(1)`, giving an exact 2-copy Hamiltonian decomposition of $K_4$
(`isHamiltonianDecomposition_fig1_repaired`).
-/

public section

namespace Papers.arxiv_2601_10697

open scoped BigOperators

/-! ## Section 1: Complete $t$-Uniform Hypergraphs and Star Hypergraphs -/

/-- The hyperedge set $\mathcal{E} = \binom{\mathcal{M}}{t}$ of the complete $t$-uniform hypergraph
$K_{m,t}$ on vertex type `M` (Section III, line 230). -/
def completeUniformEdges (M : Type*) [Fintype M] (t : ℕ) : Finset (Finset M) :=
  (Finset.univ : Finset M).powersetCard t
theorem completeUniformEdges_def (M : Type*) [Fintype M] (t : ℕ) :
    completeUniformEdges M t = (Finset.univ : Finset M).powersetCard t := by rfl
@[simp, grind =]
theorem mem_completeUniformEdges {M : Type*} [Fintype M] {t : ℕ} {e : Finset M} :
    e ∈ completeUniformEdges M t ↔ e.card = t := by simp [completeUniformEdges]
/-- The complete $t$-uniform hypergraph $K_{m,t}$ has $\binom{m}{t}$ hyperedges. -/
@[simp]
theorem card_completeUniformEdges (M : Type*) [Fintype M] (t : ℕ) :
    (completeUniformEdges M t).card = (Fintype.card M).choose t := by
  simp [completeUniformEdges, Finset.card_univ]
/-- Every hyperedge of `completeUniformEdges M t` has cardinality $t$. -/
theorem card_of_mem_completeUniformEdges {M : Type*} [Fintype M] {t : ℕ} {e : Finset M}
    (he : e ∈ completeUniformEdges M t) : e.card = t := mem_completeUniformEdges.mp he

/-- **Definition 2 (Star Hypergraphs $S_{\mathcal{H}, i}$, line 248)**:
The set of hyperedges $\mathcal{E}_i = \{e \in \mathcal{E} : i \in e\}$ incident on anchor $i$. -/
def starEdges {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) : Finset (Finset M) :=
  E.filter (fun e ↦ i ∈ e)
theorem starEdges_def {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) :
    starEdges E i = E.filter (fun e ↦ i ∈ e) := by rfl
@[simp, grind =]
theorem mem_starEdges {M : Type*} [DecidableEq M] {E : Finset (Finset M)} {i : M} {e : Finset M} :
    e ∈ starEdges E i ↔ e ∈ E ∧ i ∈ e := Finset.mem_filter
theorem starEdges_subset {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) :
    starEdges E i ⊆ E := Finset.filter_subset _ _

/-- **Definition 2 (Complete Star Hypergraph $S_i = S_{K_{m,t}, i}$, line 251)**:
The star hypergraph of $K_{m,t}$ anchored at $i \in \mathcal{M}$. -/
def completeStarEdges (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ) (i : M) : Finset (Finset M) :=
  starEdges (completeUniformEdges M t) i
theorem completeStarEdges_def (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ) (i : M) :
    completeStarEdges M t i = starEdges (completeUniformEdges M t) i := by rfl
@[simp, grind =]
theorem mem_completeStarEdges {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ} {i : M}
    {e : Finset M} : e ∈ completeStarEdges M t i ↔ e.card = t ∧ i ∈ e := by simp [completeStarEdges]

/-- For $t \ge 1$, the star hypergraph $S_i = S_{K_{m,t}, i}$ has $\binom{m-1}{t-1}$ hyperedges
(Section III, Lemma 5, line 273). -/
theorem card_completeStarEdges {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ} (ht : 1 ≤ t)
    (i : M) : (completeStarEdges M t i).card = (Fintype.card M - 1).choose (t - 1) := by
  have hbij : (completeStarEdges M t i).card =
      ((Finset.univ.erase i : Finset M).powersetCard (t - 1)).card := by
    refine Finset.card_bij (fun e _ ↦ e.erase i) ?_ ?_ ?_
    · intro e he; rcases mem_completeStarEdges.mp he with ⟨hcard, hi⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
      rw [Finset.card_erase_of_mem hi, hcard]
    · intro e₁ he₁ e₂ he₂ h
      rw [← Finset.insert_erase (mem_completeStarEdges.mp he₁).2,
        ← Finset.insert_erase (mem_completeStarEdges.mp he₂).2, h]
    · intro s hs; rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      have hi : i ∉ s := fun his ↦ (Finset.mem_erase.mp (hsub his)).1 rfl
      refine ⟨insert i s, mem_completeStarEdges.mpr ⟨?_, Finset.mem_insert_self i s⟩,
        Finset.erase_insert hi⟩
      rw [Finset.card_insert_of_notMem hi, hcard]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- For $t \ge 2$ and $j \ne i$, the number of hyperedges in $S_i = S_{K_{m,t}, i}$ containing both
$i$ and $j$ is $|\mathcal{E}_{i,j}| = \binom{m-2}{t-2}$ (Section III, Lemma 5, line 273). -/
theorem card_completeStarEdges_filter_mem {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) {i j : M} (hij : j ≠ i) :
    ((completeStarEdges M t i).filter (fun e ↦ j ∈ e)).card =
      (Fintype.card M - 2).choose (t - 2) := by
  let U : Finset M := (Finset.univ.erase i).erase j
  have hbij : ((completeStarEdges M t i).filter (fun e ↦ j ∈ e)).card =
      (U.powersetCard (t - 2)).card := by
    refine Finset.card_bij (fun e _ ↦ (e.erase i).erase j) ?_ ?_ ?_
    · intro e he; rw [Finset.mem_filter, mem_completeStarEdges] at he
      rcases he with ⟨⟨hcard, hi⟩, hj⟩
      have hj' : j ∈ e.erase i := Finset.mem_erase.mpr ⟨hij, hj⟩
      rw [Finset.mem_powersetCard]; refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_erase.mp hx with ⟨hxj, hxi⟩
        exact Finset.mem_erase.mpr
          ⟨hxj, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxi).1, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hcard]; omega
    · intro e₁ he₁ e₂ he₂ h; rw [Finset.mem_filter, mem_completeStarEdges] at he₁ he₂
      have hj₁' : j ∈ e₁.erase i := Finset.mem_erase.mpr ⟨hij, he₁.2⟩
      have hj₂' : j ∈ e₂.erase i := Finset.mem_erase.mpr ⟨hij, he₂.2⟩
      have h1 : e₁.erase i = e₂.erase i := by
        rw [← Finset.insert_erase hj₁', ← Finset.insert_erase hj₂', h]
      rw [← Finset.insert_erase he₁.1.2, ← Finset.insert_erase he₂.1.2, h1]
    · intro s hs; rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      have hj : j ∉ s := fun hjs ↦ (Finset.mem_erase.mp (hsub hjs)).1 rfl
      have hi : i ∉ s := fun his ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub his)).2).1 rfl
      have hi_ins : i ∉ insert j s := by simp [hij.symm, hi]
      refine ⟨insert i (insert j s), ?_, by rw [Finset.erase_insert hi_ins, Finset.erase_insert hj]⟩
      rw [Finset.mem_filter, mem_completeStarEdges]
      refine ⟨⟨?_, Finset.mem_insert_self i _⟩,
        Finset.mem_insert_of_mem (Finset.mem_insert_self j s)⟩
      rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hj, hcard]; omega
  have hj_mem : j ∈ (Finset.univ.erase i : Finset M) :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hj_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  exact congrFun (congrArg Nat.choose (by omega)) (t - 2)

/-- For $t \ge 2$ and $j \ne i$, the number of hyperedges in $S_i = S_{K_{m,t}, i}$ not containing
$j$ is $|\mathcal{E}_i \setminus \mathcal{E}_{i,j}| = \binom{m-1}{t-1} - \binom{m-2}{t-2}$
(Section III, Lemma 5, line 273). -/
theorem card_completeStarEdges_filter_notMem {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) {i j : M} (hij : j ≠ i) :
    ((completeStarEdges M t i).filter (fun e ↦ j ∉ e)).card =
      (Fintype.card M - 1).choose (t - 1) - (Fintype.card M - 2).choose (t - 2) := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := completeStarEdges M t i) (p := fun e ↦ j ∈ e)
  rw [card_completeStarEdges (by omega) i, card_completeStarEdges_filter_mem ht hij] at hsum; omega

/-! ### Blocklength-$t$ Star Decomposition (Lemma 4, `lemma:decomposition`) -/

/-- **Lemma 4 (`lemma:decomposition`, Section III line 256 & Appendix B lines 427–432)**:
For a $t$-uniform hypergraph $\mathcal{H} = (\mathcal{M}, \mathcal{E})$ on a linearly ordered vertex
set `M`, the $i$-th star packing piece
$\mathcal{E}_{(i)} \subseteq \mathcal{E} \times \mathrm{Fin}\,t$ collects those fictitious edge
copies $(e, l)$ for which $i$ is the $l$-th vertex of $e$ in ascending order. -/
def starPackingPiece {M : Type*} [LinearOrder M] (E : Finset (Finset M)) (t : ℕ) (i : M) :
    Finset (Finset M × Fin t) :=
  (E ×ˢ (Finset.univ : Finset (Fin t))).filter (fun p ↦
    if h : p.1.card = t then p.1.orderEmbOfFin h p.2 = i else False)
theorem starPackingPiece_def {M : Type*} [LinearOrder M] (E : Finset (Finset M)) (t : ℕ) (i : M) :
    starPackingPiece E t i =
      (E ×ˢ (Finset.univ : Finset (Fin t))).filter (fun p ↦
        if h : p.1.card = t then p.1.orderEmbOfFin h p.2 = i else False) := by rfl
@[simp, grind =]
theorem mem_starPackingPiece {M : Type*} [LinearOrder M] {E : Finset (Finset M)} {t : ℕ}
    (ht : ∀ e ∈ E, e.card = t) {i : M} {p : Finset M × Fin t} :
    p ∈ starPackingPiece E t i ↔ ∃ he : p.1 ∈ E, p.1.orderEmbOfFin (ht p.1 he) p.2 = i := by
  rw [starPackingPiece, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨he, _⟩, h⟩; have hcard := ht p.1 he; simp only [hcard, ↓reduceDIte] at h; exact ⟨he, h⟩
  · rintro ⟨he, h⟩; have hcard := ht p.1 he
    refine ⟨⟨he, Finset.mem_univ _⟩, ?_⟩; simp only [hcard, ↓reduceDIte]; exact h
/-- Each star packing piece $\mathcal{E}_{(i)}$ is a subset of
$\mathcal{E} \times \mathrm{Fin}\,t$. -/
theorem starPackingPiece_subset {M : Type*} [LinearOrder M] (E : Finset (Finset M)) (t : ℕ)
    (i : M) : starPackingPiece E t i ⊆ E ×ˢ (Finset.univ : Finset (Fin t)) :=
  Finset.filter_subset _ _
/-- **Lemma 4 (Disjointness of Star Packing Pieces, Appendix B line 431)**:
For $i \ne j$, the star packing pieces $\mathcal{E}_{(i)}$ and $\mathcal{E}_{(j)}$ are disjoint. -/
theorem pairwiseDisjoint_starPackingPiece {M : Type*} [LinearOrder M] (E : Finset (Finset M))
    (t : ℕ) :
    Pairwise (fun i j : M ↦ Disjoint (starPackingPiece E t i) (starPackingPiece E t j)) := by
  intro i j hij; rw [Finset.disjoint_left]; intro p hpi hpj
  rw [starPackingPiece, Finset.mem_filter] at hpi hpj
  rcases hpi with ⟨_, hi⟩; rcases hpj with ⟨_, hj⟩
  split_ifs at hi hj with hcard; exact hij (hi.symm.trans hj)
/-- **Lemma 4 (Exhaustiveness of Star Packing Pieces, Appendix B line 431)**:
In a $t$-uniform hypergraph, the star packing pieces $\mathcal{E}_{(i)}$ for $i \in \mathcal{M}$
partition $\mathcal{E} \times \mathrm{Fin}\,t$. -/
theorem biUnion_starPackingPiece {M : Type*} [Fintype M] [LinearOrder M] (E : Finset (Finset M))
    (t : ℕ) (ht : ∀ e ∈ E, e.card = t) :
    (Finset.univ : Finset M).biUnion (fun i ↦ starPackingPiece E t i) =
      E ×ˢ (Finset.univ : Finset (Fin t)) := by
  ext p; rw [Finset.mem_biUnion, Finset.mem_product]
  exact ⟨fun ⟨i, _, hp⟩ ↦ Finset.mem_product.mp (starPackingPiece_subset E t i hp),
    fun ⟨he, _⟩ ↦ ⟨p.1.orderEmbOfFin (ht p.1 he) p.2, Finset.mem_univ _,
      (mem_starPackingPiece ht).mpr ⟨he, rfl⟩⟩⟩
/-- Every fictitious copy $(e, l) \in \mathcal{E}_{(i)}$ projects under `Prod.fst` to an edge
$e \in \mathcal{E}_i$. -/
theorem fst_mem_starEdges_of_mem_starPackingPiece {M : Type*} [LinearOrder M]
    {E : Finset (Finset M)} {t : ℕ} (ht : ∀ e ∈ E, e.card = t) {i : M}
    {p : Finset M × Fin t} (hp : p ∈ starPackingPiece E t i) : p.1 ∈ starEdges E i := by
  rcases (mem_starPackingPiece ht).mp hp with ⟨he, hord⟩
  exact mem_starEdges.mpr ⟨he, hord ▸ Finset.orderEmbOfFin_mem p.1 (ht p.1 he) p.2⟩
/-- **Lemma 4 (Unique Copy per Edge in $\mathcal{E}_i$, Appendix B line 431)**:
On each star packing piece $\mathcal{E}_{(i)}$, `Prod.fst` is injective. -/
theorem injOn_fst_starPackingPiece {M : Type*} [LinearOrder M] {E : Finset (Finset M)} {t : ℕ}
    (ht : ∀ e ∈ E, e.card = t) (i : M) :
    Set.InjOn Prod.fst (starPackingPiece E t i : Set (Finset M × Fin t)) := by
  rintro ⟨e₁, l₁⟩ hp₁ ⟨e₂, l₂⟩ hp₂ (hfst : e₁ = e₂)
  rcases (mem_starPackingPiece ht).mp hp₁ with ⟨he₁, hord₁⟩
  rcases (mem_starPackingPiece ht).mp hp₂ with ⟨he₂, hord₂⟩
  subst hfst
  have hl : l₁ = l₂ := (e₁.orderEmbOfFin (ht e₁ he₁)).injective (hord₁.trans hord₂.symm)
  subst hl; rfl
/-- **Lemma 4 (Star Packing Piece Image Equals $\mathcal{E}_i$, Appendix B lines 429–432)**:
Under `Prod.fst`, the $i$-th star packing piece $\mathcal{E}_{(i)}$ maps onto
$\mathcal{E}_i = \mathrm{starEdges}\,E\,i$. -/
theorem image_fst_starPackingPiece {M : Type*} [LinearOrder M] {E : Finset (Finset M)} {t : ℕ}
    (ht : ∀ e ∈ E, e.card = t) (i : M) :
    (starPackingPiece E t i).image Prod.fst = starEdges E i := by
  ext e; rw [Finset.mem_image]
  refine ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ fst_mem_starEdges_of_mem_starPackingPiece ht hp, fun he ↦ ?_⟩
  rcases mem_starEdges.mp he with ⟨heE, hie⟩
  have hrange : i ∈ Set.range (e.orderEmbOfFin (ht e heE)) := by
    rw [Finset.range_orderEmbOfFin]; exact hie
  rcases hrange with ⟨l, hl⟩
  exact ⟨(e, l), (mem_starPackingPiece ht).mpr ⟨heE, hl⟩, rfl⟩
/-- **Lemma 4 (Star Packing Piece Cardinality, Appendix B lines 429–432)**:
Each star packing piece $\mathcal{E}_{(i)}$ has the same cardinality as $\mathcal{E}_i$. -/
theorem card_starPackingPiece {M : Type*} [LinearOrder M] {E : Finset (Finset M)} {t : ℕ}
    (ht : ∀ e ∈ E, e.card = t) (i : M) :
    (starPackingPiece E t i).card = (starEdges E i).card := by
  rw [← image_fst_starPackingPiece ht i,
    Finset.card_image_of_injOn (injOn_fst_starPackingPiece ht i)]
/-- **Lemma 4 (Star Packing Piece Equivalence with $\mathcal{E}_i$, Appendix B lines 429–432)**:
`Prod.fst` restricts to an explicit equivalence between `starPackingPiece E t i` and
`starEdges E i`. -/
noncomputable def starPackingPieceEquivStarEdges {M : Type*} [LinearOrder M]
    {E : Finset (Finset M)} {t : ℕ} (ht : ∀ e ∈ E, e.card = t) (i : M) :
    starPackingPiece E t i ≃ starEdges E i :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1, fst_mem_starEdges_of_mem_starPackingPiece ht p.2⟩)
    ⟨fun p₁ p₂ h ↦ Subtype.ext (injOn_fst_starPackingPiece ht i p₁.2 p₂.2 (Subtype.ext_iff.mp h)),
      fun e ↦ by
        have he : e.1 ∈ (starPackingPiece E t i).image Prod.fst := by
          rw [image_fst_starPackingPiece ht i]; exact e.2
        rcases Finset.mem_image.mp he with ⟨p, hp, hpe⟩
        exact ⟨⟨p, hp⟩, Subtype.ext hpe⟩⟩

/-! ## Section 2: Star Projections, Cycle-Inducing Hypergraphs, and Hamiltonian Packings -/

/-- **Definition 3 (`def:project`, Section IV line 305)**:
The projected edge set $P_{\mathcal{H}, i} = \{e \setminus \{i\} : e \in \mathcal{E}_i\}$ of the
star hypergraph $S_{\mathcal{H}, i}$ on vertex set $\mathcal{M} \setminus \{i\}$. -/
def projectedEdges {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) :
    Finset (Finset M) := (starEdges E i).image (fun e ↦ e.erase i)
theorem projectedEdges_def {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) :
    projectedEdges E i = (starEdges E i).image (fun e ↦ e.erase i) := by rfl
@[simp, grind =]
theorem mem_projectedEdges {M : Type*} [DecidableEq M] {E : Finset (Finset M)} {i : M}
    {e' : Finset M} : e' ∈ projectedEdges E i ↔ ∃ e ∈ E, i ∈ e ∧ e.erase i = e' := by
  simp only [projectedEdges, Finset.mem_image, mem_starEdges, and_assoc]
theorem notMem_of_mem_projectedEdges {M : Type*} [DecidableEq M] {E : Finset (Finset M)} {i : M}
    {e' : Finset M} (he' : e' ∈ projectedEdges E i) : i ∉ e' := by
  rcases mem_projectedEdges.mp he' with ⟨e, _, _, rfl⟩; exact Finset.notMem_erase i e
theorem subset_univ_erase_of_mem_projectedEdges {M : Type*} [Fintype M] [DecidableEq M]
    {E : Finset (Finset M)} {i : M} {e' : Finset M} (he' : e' ∈ projectedEdges E i) :
    e' ⊆ (Finset.univ.erase i : Finset M) := fun x hx ↦
  Finset.mem_erase.mpr ⟨fun h ↦ notMem_of_mem_projectedEdges he' (h ▸ hx), Finset.mem_univ x⟩
/-- If $\mathcal{H} = (\mathcal{M}, \mathcal{E})$ is 3-uniform, then every edge of the projection
$P_{\mathcal{H}, i}$ has cardinality 2. -/
theorem card_of_mem_projectedEdges_of_three_uniform {M : Type*} [DecidableEq M]
    {E : Finset (Finset M)} (hE : ∀ e ∈ E, e.card = 3) {i : M} {e' : Finset M}
    (he' : e' ∈ projectedEdges E i) : e'.card = 2 := by
  rcases mem_projectedEdges.mp he' with ⟨e, heE, hie, rfl⟩
  rw [Finset.card_erase_of_mem hie, hE e heE]
theorem insert_erase_of_mem_starEdges {M : Type*} [DecidableEq M] {E : Finset (Finset M)} {i : M}
    {e : Finset M} (he : e ∈ starEdges E i) : insert i (e.erase i) = e :=
  Finset.insert_erase (mem_starEdges.mp he).2
theorem erase_insert_of_mem_projectedEdges {M : Type*} [DecidableEq M] {E : Finset (Finset M)}
    {i : M} {e' : Finset M} (he' : e' ∈ projectedEdges E i) : (insert i e').erase i = e' :=
  Finset.erase_insert (notMem_of_mem_projectedEdges he')
theorem insert_mem_starEdges_of_mem_projectedEdges {M : Type*} [DecidableEq M]
    {E : Finset (Finset M)} {i : M} {e' : Finset M} (he' : e' ∈ projectedEdges E i) :
    insert i e' ∈ starEdges E i := by
  rcases mem_projectedEdges.mp he' with ⟨e, heE, hie, rfl⟩
  rw [Finset.insert_erase hie, mem_starEdges]; exact ⟨heE, hie⟩
/-- The projection map $e \mapsto e \setminus \{i\}$ is injective on $\mathcal{E}_i$. -/
theorem injOn_erase_starEdges {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) :
    Set.InjOn (fun e : Finset M ↦ e.erase i) (starEdges E i : Set (Finset M)) := by
  intro e₁ he₁ e₂ he₂ h; dsimp at h
  rw [← insert_erase_of_mem_starEdges he₁, ← insert_erase_of_mem_starEdges he₂, h]
/-- The projected graph $P_{\mathcal{H}, i}$ has the same number of edges as
$S_{\mathcal{H}, i}$. -/
@[simp]
theorem card_projectedEdges {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) :
    (projectedEdges E i).card = (starEdges E i).card :=
  Finset.card_image_of_injOn (injOn_erase_starEdges E i)
/-- Explicit equivalence between `starEdges E i` ($\mathcal{E}_i$) and `projectedEdges E i`
($P_{\mathcal{H}, i}$), with forward map $e \mapsto e \setminus \{i\}$ and inverse
$e' \mapsto \{i\} \cup e'$. -/
def starEdgesEquivProjectedEdges {M : Type*} [DecidableEq M] (E : Finset (Finset M)) (i : M) :
    starEdges E i ≃ projectedEdges E i where
  toFun e := ⟨e.1.erase i, Finset.mem_image_of_mem _ e.2⟩
  invFun e' := ⟨insert i e'.1, insert_mem_starEdges_of_mem_projectedEdges e'.2⟩
  left_inv e := Subtype.ext (insert_erase_of_mem_starEdges e.2)
  right_inv e' := Subtype.ext (erase_insert_of_mem_projectedEdges e'.2)
/-- For the complete $3$-uniform hypergraph $K_{m, 3}$, the projected graph $P_{K_{m, 3}, i}$ is
the complete 2-uniform graph on $\mathcal{M} \setminus \{i\}$ (Appendix C, lines 586 & 592). -/
theorem projectedEdges_completeUniformEdges_three {M : Type*} [Fintype M] [DecidableEq M]
    (i : M) : projectedEdges (completeUniformEdges M 3) i =
      (Finset.univ.erase i : Finset M).powersetCard 2 := by
  ext e'; rw [mem_projectedEdges, Finset.mem_powersetCard]
  constructor
  · rintro ⟨e, he, hie, rfl⟩; rw [mem_completeUniformEdges] at he
    refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
    rw [Finset.card_erase_of_mem hie, he]
  · rintro ⟨hsub, hcard⟩
    have hi : i ∉ e' := fun hie' ↦ (Finset.mem_erase.mp (hsub hie')).1 rfl
    refine ⟨insert i e', ?_, Finset.mem_insert_self i e', Finset.erase_insert hi⟩
    rw [mem_completeUniformEdges, Finset.card_insert_of_notMem hi, hcard]

/-! ### Hamiltonian Cycles on a Finite Vertex Set $V$ -/

/-- The undirected edge set $\{\{v_j, v_{j+1}\} : j \in \mathrm{ZMod}\,q\}$ of a cyclic vertex
ordering $v : \mathrm{ZMod}\,q \to M$. -/
def cycleEdgeSet {M : Type*} [DecidableEq M] {q : ℕ} (v : ZMod q → M) : Finset (Finset M) :=
  (Finset.range q).image (fun n : ℕ ↦ ({v (n : ZMod q), v ((n : ZMod q) + 1)} : Finset M))
theorem cycleEdgeSet_def {M : Type*} [DecidableEq M] {q : ℕ} (v : ZMod q → M) :
    cycleEdgeSet v = (Finset.range q).image
      (fun n : ℕ ↦ ({v (n : ZMod q), v ((n : ZMod q) + 1)} : Finset M)) := by rfl
/-- When $q > 0$ (`[NeZero q]`), `cycleEdgeSet v` is the image of `Finset.univ : Finset (ZMod q)`
under $j \mapsto \{v_j, v_{j+1}\}$. -/
theorem cycleEdgeSet_eq_univ_image {M : Type*} [DecidableEq M] {q : ℕ} [NeZero q]
    (v : ZMod q → M) : cycleEdgeSet v =
      (Finset.univ : Finset (ZMod q)).image (fun j ↦ ({v j, v (j + 1)} : Finset M)) := by
  ext e; simp only [cycleEdgeSet, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  exact ⟨fun ⟨n, _, h⟩ ↦ ⟨(n : ZMod q), h⟩, fun ⟨j, h⟩ ↦ ⟨j.val, ZMod.val_lt j, by simpa using h⟩⟩
@[simp, grind =]
theorem mem_cycleEdgeSet {M : Type*} [DecidableEq M] {q : ℕ} [NeZero q] {v : ZMod q → M}
    {e : Finset M} : e ∈ cycleEdgeSet v ↔ ∃ j : ZMod q, ({v j, v (j + 1)} : Finset M) = e := by
  rw [cycleEdgeSet_eq_univ_image, Finset.mem_image]; simp
private theorem zmod_one_ne_zero {q : ℕ} (hq : 3 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h; have hval := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega
private theorem zmod_two_ne_zero {q : ℕ} (hq : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h; have h2 : ((2 : ℕ) : ZMod q).val = 2 := ZMod.val_natCast_of_lt (by omega)
  change (2 : ZMod q).val = 2 at h2; rw [h, ZMod.val_zero] at h2; omega
/-- For an injective cyclic ordering $v : \mathrm{ZMod}\,q \to M$ with $q \ge 3$, consecutive
vertices $v_j$ and $v_{j+1}$ are distinct. -/
theorem ne_add_one_of_injective {M : Type*} {q : ℕ} (hq : 3 ≤ q) {v : ZMod q → M}
    (hv : Function.Injective v) (j : ZMod q) : v j ≠ v (j + 1) := by
  intro h; have hj : j = j + 1 := hv h
  have h1 : (1 : ZMod q) = 0 := by
    calc (1 : ZMod q) = (j + 1) - j := by ring
      _ = j - j := by rw [← hj]
      _ = 0 := by ring
  exact zmod_one_ne_zero hq h1
/-- For an injective cyclic ordering $v : \mathrm{ZMod}\,q \to M$ with $q \ge 3$, the map
$j \mapsto \{v_j, v_{j+1}\}$ is injective on $\mathrm{ZMod}\,q$. -/
theorem pair_injective_of_injective {M : Type*} [DecidableEq M] {q : ℕ} (hq : 3 ≤ q)
    {v : ZMod q → M} (hv : Function.Injective v) :
    Function.Injective (fun j : ZMod q ↦ ({v j, v (j + 1)} : Finset M)) := by
  intro i j hij; dsimp at hij
  have hi_mem : v i ∈ ({v j, v (j + 1)} : Finset M) := hij ▸ Finset.mem_insert_self _ _
  have hi1_mem : v (i + 1) ∈ ({v j, v (j + 1)} : Finset M) :=
    hij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hi1_mem
  rcases hi_mem with h1 | h1
  · exact hv h1
  · have hi_eq : i = j + 1 := hv h1
    rcases hi1_mem with h2 | h2
    · have hi1_eq : i + 1 = j := hv h2
      have h2zero : (2 : ZMod q) = 0 := by
        calc (2 : ZMod q) = (i + 1) - (i - 1) := by ring
          _ = j - (j + 1 - 1) := by rw [hi1_eq, hi_eq]
          _ = 0 := by ring
      exact False.elim (zmod_two_ne_zero hq h2zero)
    · have hi1_eq : i + 1 = j + 1 := hv h2
      have h1zero : (1 : ZMod q) = 0 := by
        calc (1 : ZMod q) = (i + 1) - i := by ring
          _ = (j + 1) - (j + 1) := by rw [hi1_eq, hi_eq]
          _ = 0 := by ring
      exact False.elim (zmod_one_ne_zero hq h1zero)
/-- For any bijection $v : \mathrm{ZMod}\,q \simeq \{x // x \in V\}$ with $q \ge 3$, every edge in
`cycleEdgeSet (fun j ↦ (v j).1)` is a 2-element subset of $V$. -/
theorem subset_and_card_two_of_mem_cycleEdgeSet {M : Type*} [DecidableEq M] {V : Finset M}
    {q : ℕ} (hq : 3 ≤ q) (v : ZMod q ≃ {x : M // x ∈ V}) {e : Finset M}
    (he : e ∈ cycleEdgeSet (fun j ↦ (v j).1)) : e ⊆ V ∧ e.card = 2 := by
  have : NeZero q := ⟨by omega⟩
  have hv : Function.Injective (fun j : ZMod q ↦ (v j).1) := Subtype.val_injective.comp v.injective
  rcases mem_cycleEdgeSet.mp he with ⟨j, rfl⟩
  refine ⟨fun x hx ↦ ?_, Finset.card_pair (ne_add_one_of_injective hq hv j)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (v j).2
  · exact (v (j + 1)).2
/-- For any injective cyclic ordering $v : \mathrm{ZMod}\,q \to M$ with $q \ge 3$, `cycleEdgeSet v`
has exactly $q$ edges. -/
theorem card_cycleEdgeSet_of_injective {M : Type*} [DecidableEq M] {q : ℕ} (hq : 3 ≤ q)
    {v : ZMod q → M} (hv : Function.Injective v) : (cycleEdgeSet v).card = q := by
  have : NeZero q := ⟨by omega⟩
  rw [cycleEdgeSet_eq_univ_image,
    Finset.card_image_of_injective _ (pair_injective_of_injective hq hv), Finset.card_univ,
    ZMod.card]
/-- For any bijection $v : \mathrm{ZMod}\,q \simeq \{x // x \in V\}$ with $q \ge 3$,
`cycleEdgeSet (fun j ↦ (v j).1)` has cardinality $q$. -/
theorem card_cycleEdgeSet {M : Type*} [DecidableEq M] {V : Finset M} {q : ℕ} (hq : 3 ≤ q)
    (v : ZMod q ≃ {x : M // x ∈ V}) : (cycleEdgeSet (fun j ↦ (v j).1)).card = q :=
  card_cycleEdgeSet_of_injective hq (Subtype.val_injective.comp v.injective)
/-- In a Hamiltonian cycle $v : \mathrm{ZMod}\,q \simeq \{x // x \in V\}$ with $q \ge 3$, the edges
incident on vertex $v_j$ are precisely $\{v_{j-1}, v_j\}$ and $\{v_j, v_{j+1}\}$. -/
theorem filter_mem_cycleEdgeSet_eq {M : Type*} [DecidableEq M] {q : ℕ} (hq : 3 ≤ q)
    {v : ZMod q → M} (hv : Function.Injective v) (j : ZMod q) :
    (cycleEdgeSet v).filter (fun e ↦ v j ∈ e) =
      ({({v (j - 1), v j} : Finset M), ({v j, v (j + 1)} : Finset M)} : Finset (Finset M)) := by
  have : NeZero q := ⟨by omega⟩
  ext e; rw [Finset.mem_filter, mem_cycleEdgeSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, rfl⟩, hj⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h
    · have hij : j = i := hv h; subst hij; exact Or.inr rfl
    · have hij : j = i + 1 := hv h; have hi : i = j - 1 := by rw [hij]; ring
      subst hi; have hsub : j - 1 + 1 = j := by ring
      rw [hsub]; exact Or.inl rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨j - 1, ?_⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hsub : j - 1 + 1 = j := by ring
      rw [hsub]
    · exact ⟨⟨j, rfl⟩, Finset.mem_insert_self _ _⟩
/-- Every vertex in a Hamiltonian cycle of length $q \ge 3$ has degree 2 in `cycleEdgeSet v`. -/
theorem degree_in_cycleEdgeSet {M : Type*} [DecidableEq M] {q : ℕ} (hq : 3 ≤ q)
    {v : ZMod q → M} (hv : Function.Injective v) (j : ZMod q) :
    ((cycleEdgeSet v).filter (fun e ↦ v j ∈ e)).card = 2 := by
  rw [filter_mem_cycleEdgeSet_eq hq hv j]
  refine Finset.card_pair fun h ↦ ?_
  have h' : ({v (j - 1), v ((j - 1) + 1)} : Finset M) = {v j, v (j + 1)} := by simpa using h
  have hj : j - 1 = j := pair_injective_of_injective hq hv h'
  have h1 : (1 : ZMod q) = 0 := by
    calc (1 : ZMod q) = j - (j - 1) := by ring
      _ = j - j := by rw [hj]
      _ = 0 := by ring
  exact zmod_one_ne_zero hq h1

/-! ### Cycle-Inducing 3-Uniform Hypergraphs (Definition 4, `def:cycind`) -/

/-- **Definition 4 (`def:cycind`, Section IV line 310)**:
A 3-uniform hypergraph $\mathcal{H} = (\mathcal{M}, \mathcal{E})$ is *cycle-inducing* with anchor
$i \in \mathcal{M}$ if every edge has cardinality 3, $\mathcal{E} = \mathcal{E}_i$,
$|\mathcal{M}| \ge 4$, and $P_{\mathcal{H}, i}$ is a Hamiltonian cycle on
$\mathcal{M} \setminus \{i\}$. -/
def IsCycleInducing3Uniform {M : Type*} [Fintype M] [DecidableEq M]
    (E : Finset (Finset M)) (i : M) : Prop :=
  (∀ e ∈ E, e.card = 3) ∧ E = starEdges E i ∧ 4 ≤ Fintype.card M ∧
  ∃ c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)},
    projectedEdges E i = cycleEdgeSet (fun j ↦ (c j).1)
theorem IsCycleInducing3Uniform_def {M : Type*} [Fintype M] [DecidableEq M]
    (E : Finset (Finset M)) (i : M) :
    IsCycleInducing3Uniform E i ↔
      (∀ e ∈ E, e.card = 3) ∧ E = starEdges E i ∧ 4 ≤ Fintype.card M ∧
      ∃ c : ZMod (Finset.univ.erase i : Finset M).card ≃
          {x : M // x ∈ (Finset.univ.erase i : Finset M)},
        projectedEdges E i = cycleEdgeSet (fun j ↦ (c j).1) := by rfl
/-- A cycle-inducing 3-uniform hypergraph on $m$ vertices has $m - 1$ hyperedges
(Appendix C, proof of Proposition 7, line 440). -/
theorem IsCycleInducing3Uniform.card_edges {M : Type*} [Fintype M] [DecidableEq M]
    {E : Finset (Finset M)} {i : M} (h : IsCycleInducing3Uniform E i) :
    E.card = Fintype.card M - 1 := by
  rcases h with ⟨_, hstar, hm, ⟨c, hproj⟩⟩
  have hcard_erase : (Finset.univ.erase i : Finset M).card = Fintype.card M - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  calc E.card = (starEdges E i).card := by rw [← hstar]
    _ = (projectedEdges E i).card := (card_projectedEdges E i).symm
    _ = (cycleEdgeSet (fun j ↦ (c j).1)).card := by rw [hproj]
    _ = (Finset.univ.erase i : Finset M).card := card_cycleEdgeSet (by omega) c
    _ = Fintype.card M - 1 := hcard_erase

/-! ### Hamiltonian Packings and Decompositions (Definition 5, `def:Hamilton`) -/

/-- **Definition 5 (`def:Hamilton`, Section IV line 328)**:
A *Hamiltonian packing* of size $p$ in $k$ copies of a 2-uniform graph $G = (V, E_G)$ is a family
of $p$ Hamiltonian cycles on $V$ (with $|V| \ge 3$) in $E_G$ such that every edge $e \in E_G$
participates in at most $k$ of the cycles. -/
def IsHamiltonianPacking {M : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset (Finset M)) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) : Prop :=
  3 ≤ V.card ∧ (∀ e ∈ E_G, e ⊆ V ∧ e.card = 2) ∧
  (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G) ∧
  (∀ e ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
    (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card ≤ k)
theorem IsHamiltonianPacking_def {M : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset (Finset M)) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) :
    IsHamiltonianPacking V E_G k p C ↔
      3 ≤ V.card ∧ (∀ e ∈ E_G, e ⊆ V ∧ e.card = 2) ∧
      (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G) ∧
      (∀ e ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
        (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card ≤ k) := by rfl
/-- **Definition 5 (`def:Hamilton`, Section IV line 331)**:
A *Hamiltonian decomposition* of $k$ copies of a 2-uniform graph $G = (V, E_G)$ into $p$
Hamiltonian cycles is a family of $p$ Hamiltonian cycles on $V$ in $E_G$ such that every edge
$e \in E_G$ participates in **exactly** $k$ of the cycles. -/
def IsHamiltonianDecomposition {M : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset (Finset M)) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) : Prop :=
  3 ≤ V.card ∧ (∀ e ∈ E_G, e ⊆ V ∧ e.card = 2) ∧
  (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G) ∧
  (∀ e ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
    (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card = k)
theorem IsHamiltonianDecomposition_def {M : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset (Finset M)) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) :
    IsHamiltonianDecomposition V E_G k p C ↔
      3 ≤ V.card ∧ (∀ e ∈ E_G, e ⊆ V ∧ e.card = 2) ∧
      (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G) ∧
      (∀ e ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
        (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card = k) := by rfl
/-- Every Hamiltonian decomposition is a Hamiltonian packing. -/
theorem IsHamiltonianDecomposition.isHamiltonianPacking {M : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset (Finset M)} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsHamiltonianDecomposition V E_G k p C) : IsHamiltonianPacking V E_G k p C :=
  ⟨h.1, h.2.1, h.2.2.1, fun e he ↦ le_of_eq (h.2.2.2 e he)⟩
/-- Double-counting identity for a family of $p$ Hamiltonian cycles in $E_G$: the sum of edge
multiplicities over $e \in E_G$ equals $p \cdot |V|$. -/
theorem sum_cycle_multiplicity_eq {M : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset (Finset M)} {p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})} (hV : 3 ≤ V.card)
    (hsub : ∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G) :
    ∑ e ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
      (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card = p * V.card := by
  calc
    ∑ e ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
        (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card
      = ∑ e ∈ E_G, ∑ s : Fin p,
          if e ∈ cycleEdgeSet (fun j ↦ (C s j).1) then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by rw [Finset.card_filter]
    _ = ∑ s : Fin p, ∑ e ∈ E_G,
          if e ∈ cycleEdgeSet (fun j ↦ (C s j).1) then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ s : Fin p, (cycleEdgeSet (fun j ↦ (C s j).1)).card :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (hsub s)]
    _ = ∑ _s : Fin p, V.card := Finset.sum_congr rfl fun s _ ↦ card_cycleEdgeSet hV (C s)
    _ = p * V.card := by simp
/-- In a Hamiltonian packing of size $p$ in $k$ copies of $G = (V, E_G)$, $p |V| \le k |E_G|$. -/
theorem IsHamiltonianPacking.mul_card_le {M : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset (Finset M)} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsHamiltonianPacking V E_G k p C) : p * V.card ≤ k * E_G.card := by
  rw [← sum_cycle_multiplicity_eq h.1 h.2.2.1, mul_comm k E_G.card, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul E_G _ k h.2.2.2
/-- In a Hamiltonian decomposition of $k$ copies of $G = (V, E_G)$ into $p$ Hamiltonian cycles,
$k |E_G| = p |V|$. -/
theorem IsHamiltonianDecomposition.mul_card_edges {M : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset (Finset M)} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsHamiltonianDecomposition V E_G k p C) : k * E_G.card = p * V.card := by
  rw [← sum_cycle_multiplicity_eq h.1 h.2.2.1]
  calc k * E_G.card = ∑ _e ∈ E_G, k := by simp [mul_comm]
    _ = ∑ e ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
          (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card :=
          Finset.sum_congr rfl fun e he ↦ (h.2.2.2 e he).symm
/-- For $k = 1$, a Hamiltonian decomposition of $G = (V, E_G)$ into $p$ cycles satisfies
$|E_G| = p |V|$ (Appendix C, proof of Corollary 10, line 603). -/
theorem IsHamiltonianDecomposition.card_edges_of_one {M : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset (Finset M)} {p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsHamiltonianDecomposition V E_G 1 p C) : E_G.card = p * V.card := by
  simpa using h.mul_card_edges
/-- A Hamiltonian packing of size $p$ in $k$ copies of $G = (V, E_G)$ with $k |E_G| = p |V|$ is
automatically a Hamiltonian decomposition. -/
theorem IsHamiltonianPacking.isHamiltonianDecomposition_of_card_eq {M : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset (Finset M)} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsHamiltonianPacking V E_G k p C) (hcard : k * E_G.card = p * V.card) :
    IsHamiltonianDecomposition V E_G k p C := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun e he ↦ ?_⟩
  by_contra hne
  have hlt := lt_of_le_of_ne (h.2.2.2 e he) hne
  have hsum_lt : ∑ e' ∈ E_G, ((Finset.univ : Finset (Fin p)).filter
      (fun s ↦ e' ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card < ∑ _e' ∈ E_G, k :=
    Finset.sum_lt_sum (fun e' he' ↦ h.2.2.2 e' he') ⟨e, he, hlt⟩
  rw [sum_cycle_multiplicity_eq h.1 h.2.2.1, Finset.sum_const, smul_eq_mul,
    mul_comm E_G.card k, hcard] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-! ### Lifting Hamiltonian Cycles from $P_{\mathcal{H}, i}$ to Cycle-Inducing Hypergraphs -/

/-- Lifting a Hamiltonian cycle $c$ on $\mathcal{M} \setminus \{i\}$ by inserting the anchor vertex
$i$ into every cycle edge (Appendix C, proof of Theorem 8, line 469). -/
def liftedCycleEdges {M : Type*} [Fintype M] [DecidableEq M] (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) : Finset (Finset M) :=
  (cycleEdgeSet (fun j ↦ (c j).1)).image (fun e' ↦ insert i e')
theorem liftedCycleEdges_def {M : Type*} [Fintype M] [DecidableEq M] (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) :
    liftedCycleEdges i c =
      (cycleEdgeSet (fun j ↦ (c j).1)).image (fun e' ↦ insert i e') := by rfl
@[simp, grind =]
theorem mem_liftedCycleEdges_iff {M : Type*} [Fintype M] [DecidableEq M]
    (hm : 4 ≤ Fintype.card M) (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) {e : Finset M} :
    e ∈ liftedCycleEdges i c ↔ i ∈ e ∧ e.erase i ∈ cycleEdgeSet (fun j ↦ (c j).1) := by
  have hq : 3 ≤ (Finset.univ.erase i : Finset M).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  rw [liftedCycleEdges, Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    have hsub := (subset_and_card_two_of_mem_cycleEdgeSet hq c he').1
    have hi : i ∉ e' := fun hie' ↦ (Finset.mem_erase.mp (hsub hie')).1 rfl
    rw [Finset.erase_insert hi]; exact ⟨Finset.mem_insert_self i e', he'⟩
  · rintro ⟨hie, he'⟩; exact ⟨e.erase i, he', Finset.insert_erase hie⟩
/-- Every lifted cycle `liftedCycleEdges i c` on $m \ge 4$ vertices is a cycle-inducing 3-uniform
hypergraph anchored at $i$ (Appendix C, proof of Theorem 8, line 470). -/
theorem isCycleInducing3Uniform_liftedCycleEdges {M : Type*} [Fintype M] [DecidableEq M]
    (hm : 4 ≤ Fintype.card M) (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) :
    IsCycleInducing3Uniform (liftedCycleEdges i c) i := by
  have hq : 3 ≤ (Finset.univ.erase i : Finset M).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  have hstar : liftedCycleEdges i c = starEdges (liftedCycleEdges i c) i := by
    ext e; rw [mem_starEdges]
    exact ⟨fun he ↦ ⟨he, ((mem_liftedCycleEdges_iff hm i c).mp he).1⟩, fun h ↦ h.1⟩
  refine ⟨?_, hstar, hm, ⟨c, ?_⟩⟩
  · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rcases subset_and_card_two_of_mem_cycleEdgeSet hq c he' with ⟨hsub, hcard⟩
    have hi : i ∉ e' := fun hie' ↦ (Finset.mem_erase.mp (hsub hie')).1 rfl
    rw [Finset.card_insert_of_notMem hi, hcard]
  · ext e'; rw [projectedEdges, ← hstar, Finset.mem_image]
    refine ⟨fun ⟨e, he, h⟩ ↦ h ▸ ((mem_liftedCycleEdges_iff hm i c).mp he).2, fun he' ↦ ?_⟩
    have hsub := (subset_and_card_two_of_mem_cycleEdgeSet hq c he').1
    have hi : i ∉ e' := fun hie' ↦ (Finset.mem_erase.mp (hsub hie')).1 rfl
    exact ⟨insert i e', Finset.mem_image_of_mem _ he', Finset.erase_insert hi⟩
/-- If $C$ is a Hamiltonian packing of size $p$ in $k$ copies of $P_{\mathcal{H}, i}$, then every
lifted cycle `liftedCycleEdges i (C s)` is a cycle-inducing 3-uniform subhypergraph of
$S_{\mathcal{H}, i}$, and every hyperedge $e \in \mathcal{E}$ participates in at most $k$ of the
$p$ lifted cycle-inducing subhypergraphs (and $0$ if $i \notin e$). -/
theorem liftedCycleEdges_subset_and_multiplicity_le {M : Type*} [Fintype M] [DecidableEq M]
    {E : Finset (Finset M)} {i : M} {k p : ℕ}
    {C : Fin p → (ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})}
    (hpack : IsHamiltonianPacking (Finset.univ.erase i) (projectedEdges E i) k p C) :
    (∀ s : Fin p, IsCycleInducing3Uniform (liftedCycleEdges i (C s)) i ∧
      liftedCycleEdges i (C s) ⊆ starEdges E i) ∧
    (∀ e ∈ E, ((Finset.univ : Finset (Fin p)).filter
      (fun s ↦ e ∈ liftedCycleEdges i (C s))).card ≤ if i ∈ e then k else 0) := by
  have hm : 4 ≤ Fintype.card M := by
    have hq := hpack.1
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hq; omega
  refine ⟨fun s ↦ ⟨isCycleInducing3Uniform_liftedCycleEdges hm i (C s), fun e he ↦ ?_⟩,
    fun e he ↦ ?_⟩
  · rcases (mem_liftedCycleEdges_iff hm i (C s)).mp he with ⟨hie, he'⟩
    have hins := insert_mem_starEdges_of_mem_projectedEdges (hpack.2.2.1 s he')
    rwa [Finset.insert_erase hie] at hins
  · split_ifs with hie
    · have hproj : e.erase i ∈ projectedEdges E i :=
        Finset.mem_image_of_mem _ (mem_starEdges.mpr ⟨he, hie⟩)
      have hfilter : (Finset.univ : Finset (Fin p)).filter (fun s ↦ e ∈ liftedCycleEdges i (C s)) =
          (Finset.univ : Finset (Fin p)).filter
            (fun s ↦ e.erase i ∈ cycleEdgeSet (fun j ↦ (C s j).1)) := by
        ext s; simp [mem_liftedCycleEdges_iff hm i (C s), hie]
      rw [hfilter]; exact hpack.2.2.2 (e.erase i) hproj
    · simp only [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies]
      exact fun s he_mem ↦ hie ((mem_liftedCycleEdges_iff hm i (C s)).mp he_mem).1

/-! ## Section 3: Figures 1 & 2, Walecki's Odd-$q$ Theorem, and Even-$q$ 2-Copy Decomposition -/

/-- Helper constructing a Hamiltonian cycle on `Finset.univ : Finset (Fin 4)` from mutually
inverse permutations `f g : Fin 4 → Fin 4`. -/
def mkFin4Cycle (f g : Fin 4 → Fin 4) (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) :
    ZMod (Finset.univ : Finset (Fin 4)).card ≃
      {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))} :=
  ⟨fun j ↦ ⟨f j, Finset.mem_univ _⟩, fun x ↦ g x.1, hfg, fun x ↦ Subtype.ext (hgf x.1)⟩
/-- Helper constructing a Hamiltonian cycle on `Finset.univ : Finset (Fin 6)` from mutually
inverse permutations `f g : Fin 6 → Fin 6`. -/
def mkFin6Cycle (f g : Fin 6 → Fin 6) (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) :
    ZMod (Finset.univ : Finset (Fin 6)).card ≃
      {x : Fin 6 // x ∈ (Finset.univ : Finset (Fin 6))} :=
  ⟨fun j ↦ ⟨f j, Finset.mem_univ _⟩, fun x ↦ g x.1, hfg, fun x ↦ Subtype.ext (hgf x.1)⟩

/-! ### Figure 1 (`fig:K4-final`, Appendix C lines 473–511): Literal vs. Repaired $K_4$ Cycles -/

/-- Cycle 1 of Figure 1 (`fig:K4-final`, line 484): `(1)--(2)--(3)--(4)--(1)` on `Fin 4`. -/
def fig1Cycle1 : ZMod (Finset.univ : Finset (Fin 4)).card ≃
    {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))} :=
  mkFin4Cycle ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)
/-- Cycle 2 of Figure 1 (`fig:K4-final`, lines 494–495): `(1)--(3)--(2)--(4)--(1)` on `Fin 4`. -/
def fig1Cycle2 : ZMod (Finset.univ : Finset (Fin 4)).card ≃
    {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))} :=
  mkFin4Cycle ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)
/-- Literal Cycle 3 of Figure 1 (`fig:K4-final`, line 505): `(1)--(4)--(2)--(3)--(1)` on `Fin 4`. -/
def fig1LiteralCycle3 : ZMod (Finset.univ : Finset (Fin 4)).card ≃
    {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))} :=
  mkFin4Cycle ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)
/-- Repaired Cycle 3 for Figure 1 (`fig:K4-final`, swapping vertices 2 and 4 in Figure 1(c)):
`(1)--(2)--(4)--(3)--(1)` on `Fin 4`. -/
def fig1RepairedCycle3 : ZMod (Finset.univ : Finset (Fin 4)).card ≃
    {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))} :=
  mkFin4Cycle ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)
/-- The 3 literal cycles of Figure 1 (`fig:K4-final`, lines 473–508). -/
def fig1LiteralCycles : Fin 3 → (ZMod (Finset.univ : Finset (Fin 4)).card ≃
    {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))})
  | ⟨0, _⟩ => fig1Cycle1
  | ⟨1, _⟩ => fig1Cycle2
  | ⟨2, _⟩ => fig1LiteralCycle3
/-- The 3 repaired cycles of Figure 1 (`fig:K4-final`), with Cycle 3 replaced by
`(1)--(2)--(4)--(3)--(1)`. -/
def fig1RepairedCycles : Fin 3 → (ZMod (Finset.univ : Finset (Fin 4)).card ≃
    {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))})
  | ⟨0, _⟩ => fig1Cycle1
  | ⟨1, _⟩ => fig1Cycle2
  | ⟨2, _⟩ => fig1RepairedCycle3
/-- **Discrepancy Verification for Figure 1(c) (`fig:K4-final`, line 505)**:
Literal Cycle 3 `(1)--(4)--(2)--(3)--(1)` has the exact same undirected edge set as Cycle 2
`(1)--(3)--(2)--(4)--(1)`. -/
theorem fig1_literal_cycle3_edgeSet_eq_cycle2 :
    cycleEdgeSet (fun j ↦ (fig1LiteralCycle3 j).1) =
      cycleEdgeSet (fun j ↦ (fig1Cycle2 j).1) := by decide
/-- Across the 3 literal cycles of Figure 1, edge `{0, 3}` (vertices `{1, 4}`) has
multiplicity 3. -/
theorem fig1_literal_multiplicity_edge14 :
    ((Finset.univ : Finset (Fin 3)).filter (fun s ↦ ({0, 3} : Finset (Fin 4)) ∈
      cycleEdgeSet (fun j ↦ (fig1LiteralCycles s j).1))).card = 3 := by decide
/-- Across the 3 literal cycles of Figure 1, edge `{1, 2}` (vertices `{2, 3}`) has
multiplicity 3. -/
theorem fig1_literal_multiplicity_edge23 :
    ((Finset.univ : Finset (Fin 3)).filter (fun s ↦ ({1, 2} : Finset (Fin 4)) ∈
      cycleEdgeSet (fun j ↦ (fig1LiteralCycles s j).1))).card = 3 := by decide
/-- Across the 3 literal cycles of Figure 1, edge `{0, 1}` (vertices `{1, 2}`) has
multiplicity 1. -/
theorem fig1_literal_multiplicity_edge12 :
    ((Finset.univ : Finset (Fin 3)).filter (fun s ↦ ({0, 1} : Finset (Fin 4)) ∈
      cycleEdgeSet (fun j ↦ (fig1LiteralCycles s j).1))).card = 1 := by decide
/-- Across the 3 literal cycles of Figure 1, edge `{2, 3}` (vertices `{3, 4}`) has
multiplicity 1. -/
theorem fig1_literal_multiplicity_edge34 :
    ((Finset.univ : Finset (Fin 3)).filter (fun s ↦ ({2, 3} : Finset (Fin 4)) ∈
      cycleEdgeSet (fun j ↦ (fig1LiteralCycles s j).1))).card = 1 := by decide
/-- The 3 literal cycles of Figure 1 do not form a 2-copy Hamiltonian packing of $K_4$. -/
theorem not_isHamiltonianPacking_fig1_literal :
    ¬ IsHamiltonianPacking (Finset.univ : Finset (Fin 4))
        (completeUniformEdges (Fin 4) 2) 2 3 fig1LiteralCycles := by
  intro h; have hle := h.2.2.2 ({0, 3} : Finset (Fin 4)) (by decide)
  rw [fig1_literal_multiplicity_edge14] at hle; omega
/-- The 3 literal cycles of Figure 1 do not form a 2-copy Hamiltonian decomposition of $K_4$. -/
theorem not_isHamiltonianDecomposition_fig1_literal :
    ¬ IsHamiltonianDecomposition (Finset.univ : Finset (Fin 4))
        (completeUniformEdges (Fin 4) 2) 2 3 fig1LiteralCycles :=
  fun h ↦ not_isHamiltonianPacking_fig1_literal h.isHamiltonianPacking
/-- **Repaired Figure 1 (`fig:K4-final`)**:
With Cycle 3 repaired to `(1)--(2)--(4)--(3)--(1)`, the 3 cycles form an exact Hamiltonian
decomposition of 2 copies of $K_4$. -/
theorem isHamiltonianDecomposition_fig1_repaired :
    IsHamiltonianDecomposition (Finset.univ : Finset (Fin 4))
      (completeUniformEdges (Fin 4) 2) 2 3 fig1RepairedCycles :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ### Figure 2 (`fig:K6-final`, Appendix C lines 516–578): 2-Copy Decomposition of $K_6$ -/

/-- Cycle 1 of Figure 2 (`fig:K6-final`, line 524): `(1)--(4)--(3)--(5)--(2)--(6)--(1)`. -/
def fig2Cycle1 : ZMod (Finset.univ : Finset (Fin 6)).card ≃
    {x : Fin 6 // x ∈ (Finset.univ : Finset (Fin 6))} :=
  mkFin6Cycle ![0, 3, 2, 4, 1, 5] ![0, 4, 2, 1, 3, 5] (by decide) (by decide)
/-- Cycle 2 of Figure 2 (`fig:K6-final`, line 535): `(1)--(5)--(6)--(4)--(2)--(3)--(1)`. -/
def fig2Cycle2 : ZMod (Finset.univ : Finset (Fin 6)).card ≃
    {x : Fin 6 // x ∈ (Finset.univ : Finset (Fin 6))} :=
  mkFin6Cycle ![0, 4, 5, 3, 1, 2] ![0, 4, 5, 3, 1, 2] (by decide) (by decide)
/-- Cycle 3 of Figure 2 (`fig:K6-final`, lines 546–547): `(1)--(2)--(4)--(3)--(6)--(5)--(1)`. -/
def fig2Cycle3 : ZMod (Finset.univ : Finset (Fin 6)).card ≃
    {x : Fin 6 // x ∈ (Finset.univ : Finset (Fin 6))} :=
  mkFin6Cycle ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4] (by decide) (by decide)
/-- Cycle 4 of Figure 2 (`fig:K6-final`, lines 558–559): `(1)--(6)--(4)--(5)--(2)--(3)--(1)`. -/
def fig2Cycle4 : ZMod (Finset.univ : Finset (Fin 6)).card ≃
    {x : Fin 6 // x ∈ (Finset.univ : Finset (Fin 6))} :=
  mkFin6Cycle ![0, 5, 3, 4, 1, 2] ![0, 4, 5, 2, 3, 1] (by decide) (by decide)
/-- Cycle 5 of Figure 2 (`fig:K6-final`, line 571): `(1)--(4)--(5)--(3)--(6)--(2)--(1)`. -/
def fig2Cycle5 : ZMod (Finset.univ : Finset (Fin 6)).card ≃
    {x : Fin 6 // x ∈ (Finset.univ : Finset (Fin 6))} :=
  mkFin6Cycle ![0, 3, 4, 2, 5, 1] ![0, 5, 3, 1, 2, 4] (by decide) (by decide)
/-- The 5 Hamiltonian cycles of Figure 2 (`fig:K6-final`, lines 516–578). -/
def fig2Cycles : Fin 5 → (ZMod (Finset.univ : Finset (Fin 6)).card ≃
    {x : Fin 6 // x ∈ (Finset.univ : Finset (Fin 6))})
  | ⟨0, _⟩ => fig2Cycle1
  | ⟨1, _⟩ => fig2Cycle2
  | ⟨2, _⟩ => fig2Cycle3
  | ⟨3, _⟩ => fig2Cycle4
  | ⟨4, _⟩ => fig2Cycle5
/-- The 15 edges colored `copyone` in Figure 2 (`fig:K6-final`, lines 524, 535, 546, 558). -/
def fig2CopyOneEdges : Finset (Finset (Fin 6)) :=
  cycleEdgeSet (fun j ↦ (fig2Cycle1 j).1) ∪ cycleEdgeSet (fun j ↦ (fig2Cycle2 j).1) ∪
  ({({0, 1} : Finset (Fin 6)), ({2, 5} : Finset (Fin 6)),
    ({3, 4} : Finset (Fin 6))} : Finset (Finset (Fin 6)))
/-- The 15 edges colored `copytwo` in Figure 2 (`fig:K6-final`, lines 547, 558–559, 571). -/
def fig2CopyTwoEdges : Finset (Finset (Fin 6)) :=
  ({({1, 3} : Finset (Fin 6)), ({2, 3} : Finset (Fin 6)), ({4, 5} : Finset (Fin 6)),
    ({0, 4} : Finset (Fin 6)), ({0, 5} : Finset (Fin 6)), ({3, 5} : Finset (Fin 6)),
    ({1, 4} : Finset (Fin 6)), ({1, 2} : Finset (Fin 6)),
    ({0, 2} : Finset (Fin 6))} : Finset (Finset (Fin 6))) ∪
  cycleEdgeSet (fun j ↦ (fig2Cycle5 j).1)
/-- The `copyone` edges in Figure 2 partition all $\binom{6}{2} = 15$ edges of $K_6$. -/
theorem fig2CopyOneEdges_eq_completeUniformEdges :
    fig2CopyOneEdges = completeUniformEdges (Fin 6) 2 := by decide
/-- The `copytwo` edges in Figure 2 partition all $\binom{6}{2} = 15$ edges of $K_6$. -/
theorem fig2CopyTwoEdges_eq_completeUniformEdges :
    fig2CopyTwoEdges = completeUniformEdges (Fin 6) 2 := by decide
/-- **Figure 2 (`fig:K6-final`, Appendix C lines 516–578 & 592)**:
The 5 cycles of Figure 2 form an exact Hamiltonian decomposition of 2 copies of $K_6$. -/
theorem isHamiltonianDecomposition_fig2_K6 :
    IsHamiltonianDecomposition (Finset.univ : Finset (Fin 6))
      (completeUniformEdges (Fin 6) 2) 2 5 fig2Cycles :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ### Walecki's Construction for Complete Graphs $K_q$ (Odd and Even $q$) -/

/-- Walecki's alternating zig-zag sequence $0, 1, -1, 2, -2, \dots$ in $\mathrm{ZMod}\,N$:
$z(2r) = -r$ and $z(2r + 1) = r + 1$. -/
def waleckiZigZag (N : ℕ) (m : ℕ) : ZMod N :=
  if m % 2 = 0 then -((m / 2 : ℕ) : ZMod N) else ((m / 2 + 1 : ℕ) : ZMod N)
/-- Inverse of `waleckiZigZag N` mapping `ZMod N` to $\{0, 1, \dots, N - 1\}$. -/
def waleckiZigZagInv (N : ℕ) (x : ZMod N) : ℕ :=
  if x.val = 0 then 0 else if x.val ≤ N / 2 then 2 * x.val - 1 else 2 * (N - x.val)
private theorem waleckiZigZagInv_waleckiZigZag {N : ℕ} {m : ℕ} (hm : m < N) :
    waleckiZigZagInv N (waleckiZigZag N m) = m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [waleckiZigZag, waleckiZigZagInv]
  · by_cases hpar : m % 2 = 0
    · have hrN : m / 2 < N := by omega
      have hcast : -((m / 2 : ℕ) : ZMod N) = ((N - m / 2 : ℕ) : ZMod N) := by
        rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hrN),
          ZMod.natCast_self]
      have hval : (waleckiZigZag N m).val = N - m / 2 := by
        simp only [waleckiZigZag, hpar, ↓reduceIte, hcast]; exact ZMod.val_natCast_of_lt (by omega)
      have h1 : N - m / 2 ≠ 0 := by omega
      have h2 : ¬ (N - m / 2 ≤ N / 2) := by omega
      simp only [waleckiZigZagInv, hval, h1, h2, ↓reduceIte]; omega
    · have hrN : m / 2 + 1 < N := by omega
      have hval : (waleckiZigZag N m).val = m / 2 + 1 := by
        simp only [waleckiZigZag, hpar, ↓reduceIte]; exact ZMod.val_natCast_of_lt hrN
      have h1 : m / 2 + 1 ≠ 0 := by omega
      have h2 : m / 2 + 1 ≤ N / 2 := by omega
      simp only [waleckiZigZagInv, hval, h1, h2, ↓reduceIte]; omega
private theorem waleckiZigZag_zero (N : ℕ) : waleckiZigZag N 0 = 0 := by simp [waleckiZigZag]
private theorem waleckiZigZag_add_succ (N : ℕ) (m : ℕ) :
    waleckiZigZag N m + waleckiZigZag N (m + 1) = if m % 2 = 0 then 1 else 0 := by
  by_cases hpar : m % 2 = 0
  · have hpar1 : (m + 1) % 2 ≠ 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    simp only [waleckiZigZag, hpar, hpar1, ↓reduceIte, hdiv]; push_cast; ring
  · have hpar1 : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
    simp only [waleckiZigZag, hpar, hpar1, ↓reduceIte, hdiv]; ring
/-- The $s$-rotated Walecki vertex ordering on `Option (ZMod N)` of length $N + 1$, visiting
`none` at step $0$ and `some (s + waleckiZigZag N (j.val - 1))` at step $1 \le j.\mathrm{val}$. -/
def waleckiCycleFun (N : ℕ) (s : ZMod N) (j : ZMod (N + 1)) : Option (ZMod N) :=
  if j.val = 0 then none else some (s + waleckiZigZag N (j.val - 1))
private theorem waleckiCycleFun_injective {N : ℕ} (s : ZMod N) :
    Function.Injective (waleckiCycleFun N s) := by
  intro i j hij; dsimp [waleckiCycleFun] at hij
  have hi_lt : i.val < N + 1 := ZMod.val_lt i
  have hj_lt : j.val < N + 1 := ZMod.val_lt j
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
    simp only [hi0, hj0, ↓reduceIte] at hij
  · exact ZMod.val_injective _ (hi0.trans hj0.symm)
  · nomatch hij
  · nomatch hij
  · have hzig : waleckiZigZag N (i.val - 1) = waleckiZigZag N (j.val - 1) :=
      add_left_cancel (Option.some.inj hij)
    have hinv := congrArg (waleckiZigZagInv N) hzig
    rw [waleckiZigZagInv_waleckiZigZag (by omega),
      waleckiZigZagInv_waleckiZigZag (by omega)] at hinv
    exact ZMod.val_injective _ (by omega)
/-- The $s$-rotated Walecki cycle as an explicit equivalence
$\mathrm{ZMod}\,(N + 1) \simeq \mathrm{Option}\,(\mathrm{ZMod}\,N)$. -/
noncomputable def waleckiCycleEquiv (N : ℕ) [NeZero N] (s : ZMod N) :
    ZMod (N + 1) ≃ Option (ZMod N) :=
  Equiv.ofBijective (waleckiCycleFun N s)
    ((Fintype.bijective_iff_injective_and_card (waleckiCycleFun N s)).mpr
      ⟨waleckiCycleFun_injective s, by simp⟩)
@[simp]
theorem waleckiCycleEquiv_apply (N : ℕ) [NeZero N] (s : ZMod N) (j : ZMod (N + 1)) :
    waleckiCycleEquiv N s j = waleckiCycleFun N s j := by rfl
private theorem mem_cycleEdgeSet_waleckiCycleFun {N : ℕ} (hN : 2 ≤ N) (s : ZMod N)
    {e : Finset (Option (ZMod N))} (he : e ∈ cycleEdgeSet (waleckiCycleFun N s)) :
    e = {none, some s} ∨ e = {none, some (s + waleckiZigZag N (N - 1))} ∨
    ∃ m < N - 1, e = {some (s + waleckiZigZag N m), some (s + waleckiZigZag N (m + 1))} := by
  rw [cycleEdgeSet, Finset.mem_image] at he; rcases he with ⟨n, hn, rfl⟩
  rw [Finset.mem_range] at hn
  have hn1_cast : ((n : ℕ) : ZMod (N + 1)) + 1 = ((n + 1 : ℕ) : ZMod (N + 1)) := by
    push_cast; rfl
  rcases eq_or_ne n 0 with rfl | hn0
  · left
    have h1 : (((0 : ℕ) : ZMod (N + 1)) + 1).val = 1 := by
      rw [hn1_cast, zero_add]; exact ZMod.val_natCast_of_lt (by omega)
    dsimp [waleckiCycleFun]; rw [h1]; simp [waleckiZigZag_zero]
  · rcases eq_or_ne n N with hn_eq | hnN
    · subst hn_eq; right; left
      have hNval : ((n : ℕ) : ZMod (n + 1)).val = n := ZMod.val_natCast_of_lt (by omega)
      have hN1 : (((n : ℕ) : ZMod (n + 1)) + 1).val = 0 := by
        rw [hn1_cast, ZMod.natCast_self, ZMod.val_zero]
      dsimp [waleckiCycleFun]; rw [hNval, hN1]; simp [hn0, Finset.pair_comm]
    · right; right; refine ⟨n - 1, by omega, ?_⟩
      have hnval : ((n : ℕ) : ZMod (N + 1)).val = n := ZMod.val_natCast_of_lt (by omega)
      have hn1val : (((n : ℕ) : ZMod (N + 1)) + 1).val = n + 1 := by
        rw [hn1_cast]; exact ZMod.val_natCast_of_lt (by omega)
      have hsub : n - 1 + 1 = n := by omega
      dsimp [waleckiCycleFun]; rw [hnval, hn1val]; simp [hn0, hsub]
private theorem eq_of_pair_eq_pair {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab rfl)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (hab rfl)
private theorem walecki_edge_cases {N : ℕ} (hN : 2 ≤ N) (s : ZMod N)
    {e : Finset (Option (ZMod N))} (he_mem : e ∈ cycleEdgeSet (waleckiCycleFun N s)) :
    (∀ x : ZMod N, e = {none, some x} → s = x ∨ s + waleckiZigZag N (N - 1) = x) ∧
    (∀ x y : ZMod N, x ≠ y → e = {some x, some y} → 2 * s = x + y ∨ 2 * s + 1 = x + y) := by
  have hcases := mem_cycleEdgeSet_waleckiCycleFun hN s he_mem
  refine ⟨?_, ?_⟩
  · intro x hx; subst hx; rcases hcases with h1 | h2 | ⟨m, _, h3⟩
    · rcases eq_of_pair_eq_pair (by simp) h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inl (Option.some.inj h).symm
      · nomatch h
    · rcases eq_of_pair_eq_pair (by simp) h2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inr (Option.some.inj h).symm
      · nomatch h
    · rcases eq_of_pair_eq_pair (by simp) h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> nomatch h
  · intro x y hxy hxy_eq; subst hxy_eq
    have hne_some : (some x : Option (ZMod N)) ≠ some y := fun h ↦ hxy (Option.some.inj h)
    rcases hcases with h1 | h2 | ⟨m, _, h3⟩
    · rcases eq_of_pair_eq_pair hne_some h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> nomatch h
    · rcases eq_of_pair_eq_pair hne_some h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> nomatch h
    · have hsum : x + y = (s + waleckiZigZag N m) + (s + waleckiZigZag N (m + 1)) := by
        rcases eq_of_pair_eq_pair hne_some h3 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [Option.some.inj hx, Option.some.inj hy]
        · rw [Option.some.inj hx, Option.some.inj hy, add_comm]
      have hsum' : x + y = 2 * s + (waleckiZigZag N m + waleckiZigZag N (m + 1)) := by
        rw [hsum]; ring
      rw [waleckiZigZag_add_succ] at hsum'
      split_ifs at hsum' with hpar
      · exact Or.inr hsum'.symm
      · rw [add_zero] at hsum'; exact Or.inl hsum'.symm
private theorem option_card_two_cases {α : Type*} [DecidableEq α] {e : Finset (Option α)}
    (he : e.card = 2) :
    (∃ x : α, e = {none, some x}) ∨ (∃ x y : α, x ≠ y ∧ e = {some x, some y}) := by
  rcases Finset.card_eq_two.mp he with ⟨u, v, huv, rfl⟩
  cases u with
  | none =>
    cases v with
    | none => exact False.elim (huv rfl)
    | some x => exact Or.inl ⟨x, rfl⟩
  | some x =>
    cases v with
    | none => rw [Finset.pair_comm]; exact Or.inl ⟨x, rfl⟩
    | some y => exact Or.inr ⟨x, y, fun h ↦ huv (congrArg some h), rfl⟩
private def zmodCastEquiv {q m : ℕ} (h : q = m) : ZMod q ≃ ZMod m := h ▸ Equiv.refl (ZMod q)
private theorem zmodCastEquiv_add_one {q m : ℕ} (h : q = m) (j : ZMod q) :
    zmodCastEquiv h (j + 1) = zmodCastEquiv h j + 1 := by subst h; rfl

/-- General transfer principle: if a family of $p$ Hamiltonian cycles on `Option (ZMod N)` has
edge multiplicity at most $k$ on every 2-element subset of `Option (ZMod N)` and satisfies
$k \binom{N+1}{2} = p (N + 1)$, then transferring along any equivalence with $V$ yields an exact
Hamiltonian decomposition of $k$ copies of $K_V$ into $p$ Hamiltonian cycles. -/
private theorem exists_hamiltonianDecomposition_complete_of_option {M : Type*} [DecidableEq M]
    (V : Finset M) {N k p : ℕ} (hN : 2 ≤ N) (hV : V.card = N + 1) (rot : Fin p → ZMod N)
    (hmult : ∀ d : Finset (Option (ZMod N)), d.card = 2 →
      ((Finset.univ : Finset (Fin p)).filter
        (fun s ↦ d ∈ cycleEdgeSet (waleckiCycleFun N (rot s)))).card ≤ k)
    (hcard : k * (N + 1).choose 2 = p * (N + 1)) :
    ∃ C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V}),
      IsHamiltonianDecomposition V (V.powersetCard 2) k p C := by
  have : NeZero N := ⟨by omega⟩
  let eV : Option (ZMod N) ≃ {x : M // x ∈ V} := Fintype.equivOfCardEq (by simp [hV])
  let emb : Option (ZMod N) ↪ M := ⟨fun u ↦ (eV u).1, Subtype.val_injective.comp eV.injective⟩
  let zEquiv : ZMod V.card ≃ ZMod (N + 1) := zmodCastEquiv hV
  let C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V}) :=
    fun s ↦ zEquiv.trans ((waleckiCycleEquiv N (rot s)).trans eV)
  have hEdgeSet : ∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) =
      (cycleEdgeSet (waleckiCycleFun N (rot s))).image (fun d ↦ d.map emb) := by
    intro s
    have : NeZero V.card := ⟨by omega⟩
    have : NeZero (N + 1) := ⟨by omega⟩
    ext e; rw [mem_cycleEdgeSet, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨{waleckiCycleFun N (rot s) (zEquiv j), waleckiCycleFun N (rot s) (zEquiv j + 1)},
        mem_cycleEdgeSet.mpr ⟨zEquiv j, rfl⟩, ?_⟩
      ext x; simp [C, zEquiv, emb, zmodCastEquiv_add_one]
    · rintro ⟨d, hd, rfl⟩; rcases mem_cycleEdgeSet.mp hd with ⟨j', rfl⟩
      refine ⟨zEquiv.symm j', ?_⟩; ext x; simp [C, zEquiv, emb, zmodCastEquiv_add_one]
  refine ⟨C, IsHamiltonianPacking.isHamiltonianDecomposition_of_card_eq
    ⟨by omega, fun e he ↦ Finset.mem_powersetCard.mp he,
      fun s e he ↦ Finset.mem_powersetCard.mpr
        (subset_and_card_two_of_mem_cycleEdgeSet (by omega) (C s) he), ?_⟩ ?_⟩
  · intro e he; rcases Finset.mem_powersetCard.mp he with ⟨heV, he_card⟩
    let d : Finset (Option (ZMod N)) :=
      (Finset.univ : Finset (Option (ZMod N))).filter (fun u ↦ emb u ∈ e)
    have hd_map : d.map emb = e := by
      ext x; rw [Finset.mem_map]
      refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (Finset.mem_filter.mp hu).2, fun hxe ↦ ?_⟩
      let u : Option (ZMod N) := eV.symm ⟨x, heV hxe⟩
      have hu : emb u = x := by simp [u, emb]
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm ▸ hxe⟩, hu⟩
    have hd_card : d.card = 2 := by rw [← Finset.card_map emb, hd_map, he_card]
    have hfilter_eq : (Finset.univ : Finset (Fin p)).filter
        (fun s ↦ e ∈ cycleEdgeSet (fun j ↦ (C s j).1)) =
      (Finset.univ : Finset (Fin p)).filter
        (fun s ↦ d ∈ cycleEdgeSet (waleckiCycleFun N (rot s))) := by
      ext s
      rw [Finset.mem_filter, Finset.mem_filter, hEdgeSet s, ← hd_map,
        (Finset.map_injective emb).mem_finset_image]
    rw [hfilter_eq]; exact hmult d hd_card
  · rw [Finset.card_powersetCard, hV, hcard]

/-- **Walecki's Theorem for Odd $q = 2k + 1 \ge 3$ (Appendix C, Case 1 of Corollary 9, line 588)**:
For any finite vertex set $V$ of odd cardinality $q = 2k + 1$ with $k \ge 1$, 1 copy of the
complete graph $K_V$ (`V.powersetCard 2`) admits a Hamiltonian decomposition into
$k = (q - 1) / 2$ Hamiltonian cycles. -/
theorem exists_hamiltonianDecomposition_complete_odd {M : Type*} [DecidableEq M]
    (V : Finset M) {k : ℕ} (hk : 1 ≤ k) (hV : V.card = 2 * k + 1) :
    ∃ C : Fin k → (ZMod V.card ≃ {x : M // x ∈ V}),
      IsHamiltonianDecomposition V (V.powersetCard 2) 1 k C := by
  have hN : 2 ≤ 2 * k := by omega
  have : NeZero (2 * k) := ⟨by omega⟩
  have hzig_last : waleckiZigZag (2 * k) (2 * k - 1) = ((k : ℕ) : ZMod (2 * k)) := by
    have hpar : (2 * k - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k - 1) / 2 + 1 = k := by omega
    simp only [waleckiZigZag, hpar, ↓reduceIte, hdiv]
  refine exists_hamiltonianDecomposition_complete_of_option V hN hV
    (fun s : Fin k ↦ ((s.val : ℕ) : ZMod (2 * k))) ?_ ?_
  · intro d hd; rw [Finset.card_le_one]; intro s₁ hs₁ s₂ hs₂
    rw [Finset.mem_filter] at hs₁ hs₂
    rcases option_card_two_cases hd with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · have hmod : ∀ s : Fin k, ({none, some x} : Finset (Option (ZMod (2 * k)))) ∈
          cycleEdgeSet (waleckiCycleFun (2 * k) ((s.val : ℕ) : ZMod (2 * k))) →
          s.val = x.val % k := by
        intro s hs; have h := (walecki_edge_cases hN _ hs).1 x rfl
        rw [hzig_last, ← Nat.cast_add] at h
        rcases h with h | h
        · rw [← h, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt s.2]
        · rw [← h, ZMod.val_natCast_of_lt (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
      exact Fin.ext ((hmod s₁ hs₁.2).trans (hmod s₂ hs₂.2).symm)
    · have hdiv : ∀ s : Fin k, ({some x, some y} : Finset (Option (ZMod (2 * k)))) ∈
          cycleEdgeSet (waleckiCycleFun (2 * k) ((s.val : ℕ) : ZMod (2 * k))) →
          s.val = (x + y).val / 2 := by
        intro s hs; rcases (walecki_edge_cases hN _ hs).2 x y hxy rfl with h | h
        · have hcast : 2 * ((s.val : ℕ) : ZMod (2 * k)) = ((2 * s.val : ℕ) : ZMod (2 * k)) := by
            push_cast; ring
          rw [hcast] at h; rw [← h, ZMod.val_natCast_of_lt (by omega)]; omega
        · have hcast :
              2 * ((s.val : ℕ) : ZMod (2 * k)) + 1 = ((2 * s.val + 1 : ℕ) : ZMod (2 * k)) := by
            push_cast; ring
          rw [hcast] at h; rw [← h, ZMod.val_natCast_of_lt (by omega)]; omega
      exact Fin.ext ((hdiv s₁ hs₁.2).trans (hdiv s₂ hs₂.2).symm)
  · rw [one_mul, Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]

/-- **2-Copy Hamiltonian Decomposition for Even $q = 2k \ge 4$ (Appendix C, Case 2 of Corollary 9,
lines 590–595)**:
For any finite vertex set $V$ of even cardinality $q = 2k$ with $k \ge 2$ ($q \ge 4$), 2 copies of
the complete graph $K_V$ (`V.powersetCard 2`) admit a Hamiltonian decomposition into
$q - 1 = 2k - 1$ Hamiltonian cycles. -/
theorem exists_hamiltonianDecomposition_two_copies_complete_even {M : Type*} [DecidableEq M]
    (V : Finset M) {k : ℕ} (hk : 2 ≤ k) (hV : V.card = 2 * k) :
    ∃ C : Fin (2 * k - 1) → (ZMod V.card ≃ {x : M // x ∈ V}),
      IsHamiltonianDecomposition V (V.powersetCard 2) 2 (2 * k - 1) C := by
  have hN : 2 ≤ 2 * k - 1 := by omega
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have hV' : V.card = (2 * k - 1) + 1 := by omega
  have : NeZero (2 * k - 1) := ⟨by omega⟩
  have hk_two : ((k : ℕ) : ZMod (2 * k - 1)) * 2 = 1 := by
    have hcast : ((2 * k : ℕ) : ZMod (2 * k - 1)) = 1 := by
      rw [← h2k, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    calc ((k : ℕ) : ZMod (2 * k - 1)) * 2 = ((2 * k : ℕ) : ZMod (2 * k - 1)) := by
          push_cast; ring
      _ = 1 := hcast
  let toFin : ZMod (2 * k - 1) → Fin (2 * k - 1) := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
  have htoFin_cast : ∀ s : Fin (2 * k - 1), toFin ((s.val : ℕ) : ZMod (2 * k - 1)) = s :=
    fun s ↦ Fin.ext (ZMod.val_natCast_of_lt s.2)
  refine exists_hamiltonianDecomposition_complete_of_option V hN hV'
    (fun s : Fin (2 * k - 1) ↦ ((s.val : ℕ) : ZMod (2 * k - 1))) ?_ ?_
  · intro d hd; rcases option_card_two_cases hd with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · refine le_trans
        (Finset.card_le_card
          (t := {toFin x, toFin (x - waleckiZigZag (2 * k - 1) (2 * k - 1 - 1))}) ?_)
        Finset.card_le_two
      intro s hs; rw [Finset.mem_filter] at hs; rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (walecki_edge_cases hN _ hs.2).1 x rfl with h | h
      · exact Or.inl (by rw [← h, htoFin_cast])
      · right
        have hs' : ((s.val : ℕ) : ZMod (2 * k - 1)) =
            x - waleckiZigZag (2 * k - 1) (2 * k - 1 - 1) := by rw [← h]; ring
        rw [← hs', htoFin_cast]
    · refine le_trans
        (Finset.card_le_card
          (t := {toFin (((k : ℕ) : ZMod (2 * k - 1)) * (x + y)),
            toFin (((k : ℕ) : ZMod (2 * k - 1)) * (x + y - 1))}) ?_)
        Finset.card_le_two
      intro s hs; rw [Finset.mem_filter] at hs; rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (walecki_edge_cases hN _ hs.2).2 x y hxy rfl with h | h
      · left
        have hs' : ((s.val : ℕ) : ZMod (2 * k - 1)) =
            ((k : ℕ) : ZMod (2 * k - 1)) * (x + y) := by
          calc ((s.val : ℕ) : ZMod (2 * k - 1))
              = (((k : ℕ) : ZMod (2 * k - 1)) * 2) * ((s.val : ℕ) : ZMod (2 * k - 1)) := by
                rw [hk_two, one_mul]
            _ = ((k : ℕ) : ZMod (2 * k - 1)) * (2 * ((s.val : ℕ) : ZMod (2 * k - 1))) := by ring
            _ = ((k : ℕ) : ZMod (2 * k - 1)) * (x + y) := by rw [h]
        rw [← hs', htoFin_cast]
      · right
        have h' : 2 * ((s.val : ℕ) : ZMod (2 * k - 1)) = x + y - 1 := by rw [← h]; ring
        have hs' : ((s.val : ℕ) : ZMod (2 * k - 1)) =
            ((k : ℕ) : ZMod (2 * k - 1)) * (x + y - 1) := by
          calc ((s.val : ℕ) : ZMod (2 * k - 1))
              = (((k : ℕ) : ZMod (2 * k - 1)) * 2) * ((s.val : ℕ) : ZMod (2 * k - 1)) := by
                rw [hk_two, one_mul]
            _ = ((k : ℕ) : ZMod (2 * k - 1)) * (2 * ((s.val : ℕ) : ZMod (2 * k - 1))) := by ring
            _ = ((k : ℕ) : ZMod (2 * k - 1)) * (x + y - 1) := by rw [h']
        rw [← hs', htoFin_cast]
  · rw [h2k, Nat.choose_two_right]
    have hmul : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]; ring

/-! ## Section 4: Hollow 3D Kite Hypergraphs and $K_{2r, 2r}$ Hamiltonian Decomposition -/

/-- **Hollow 3D Kite Hypergraph (Section IV, line 367)**:
Given disjoint vertex sets $V_1, V_2 \subseteq \mathcal{M}$, the Hollow 3D Kite hyperedge set is
$\mathcal{E} = \{\{i, j, k\} : \{i, j\} \subseteq V_1,\, i \ne j,\, k \in V_2\}$. -/
def hollowKiteEdges {M : Type*} [DecidableEq M] (V₁ V₂ : Finset M) : Finset (Finset M) :=
  ((V₁.powersetCard 2) ×ˢ V₂).image (fun p ↦ insert p.2 p.1)
theorem hollowKiteEdges_def {M : Type*} [DecidableEq M] (V₁ V₂ : Finset M) :
    hollowKiteEdges V₁ V₂ =
      ((V₁.powersetCard 2) ×ˢ V₂).image (fun p ↦ insert p.2 p.1) := by rfl
@[simp, grind =]
theorem mem_hollowKiteEdges {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M} {e : Finset M} :
    e ∈ hollowKiteEdges V₁ V₂ ↔
      ∃ a ∈ V₁.powersetCard 2, ∃ b ∈ V₂, insert b a = e := by
  simp only [hollowKiteEdges, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩
/-- Canonical part $V_1 = \{0, \dots, 2r\}$ of size $2r + 1$ for the Hollow 3D Kite hypergraph on
`Fin (4 * r + 1)` (Section IV, line 367). -/
def hollowKiteV₁ (r : ℕ) : Finset (Fin (4 * r + 1)) :=
  Finset.univ.filter (fun x : Fin (4 * r + 1) ↦ x.val < 2 * r + 1)
/-- Canonical part $V_2 = \{2r + 1, \dots, 4r\}$ of size $2r$ for the Hollow 3D Kite hypergraph on
`Fin (4 * r + 1)` (Section IV, line 367). -/
def hollowKiteV₂ (r : ℕ) : Finset (Fin (4 * r + 1)) :=
  Finset.univ.filter (fun x : Fin (4 * r + 1) ↦ 2 * r + 1 ≤ x.val)
theorem disjoint_hollowKiteV₁_hollowKiteV₂ (r : ℕ) :
    Disjoint (hollowKiteV₁ r) (hollowKiteV₂ r) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rw [hollowKiteV₁, Finset.mem_filter] at hx₁; rw [hollowKiteV₂, Finset.mem_filter] at hx₂; omega
theorem hollowKiteV₁_union_hollowKiteV₂ (r : ℕ) :
    hollowKiteV₁ r ∪ hollowKiteV₂ r = Finset.univ := by
  ext x
  simp only [Finset.mem_union, hollowKiteV₁, hollowKiteV₂, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  exact lt_or_ge x.val (2 * r + 1)
@[simp]
theorem card_hollowKiteV₁ (r : ℕ) : (hollowKiteV₁ r).card = 2 * r + 1 := by
  have hbij : (hollowKiteV₁ r).card = (Finset.range (2 * r + 1)).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ (fun x₁ _ x₂ _ h ↦ Fin.ext h) ?_
    · intro x hx; rw [hollowKiteV₁, Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
    · intro n hn; rw [Finset.mem_range] at hn
      exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  rw [hbij, Finset.card_range]
@[simp]
theorem card_hollowKiteV₂ (r : ℕ) : (hollowKiteV₂ r).card = 2 * r := by
  have hu := Finset.card_union_of_disjoint (disjoint_hollowKiteV₁_hollowKiteV₂ r)
  rw [hollowKiteV₁_union_hollowKiteV₂, Finset.card_univ, Fintype.card_fin,
    card_hollowKiteV₁] at hu; omega
private theorem insert_inter_of_disjoint {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M}
    (hdisj : Disjoint V₁ V₂) {a : Finset M} (ha : a ⊆ V₁) {b : M} (hb : b ∈ V₂) :
    b ∉ a ∧ (insert b a) ∩ V₁ = a ∧ (insert b a) ∩ V₂ = {b} := by
  have hbV₁ : b ∉ V₁ := Finset.disjoint_right.mp hdisj hb
  have hba : b ∉ a := fun h ↦ hbV₁ (ha h)
  refine ⟨hba, ?_, ?_⟩
  · ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    refine ⟨?_, fun hxa ↦ ⟨Or.inr hxa, ha hxa⟩⟩
    rintro ⟨rfl | hxa, hxV₁⟩
    · exact False.elim (hbV₁ hxV₁)
    · exact hxa
  · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hxb ↦ ⟨Or.inl hxb, hxb ▸ hb⟩⟩
    rintro ⟨rfl | hxa, hxV₂⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj (ha hxa) hxV₂)
/-- Every hyperedge of a Hollow 3D Kite hypergraph with disjoint parts $V_1, V_2$ has
cardinality 3. -/
theorem card_of_mem_hollowKiteEdges {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M}
    (hdisj : Disjoint V₁ V₂) {e : Finset M} (he : e ∈ hollowKiteEdges V₁ V₂) : e.card = 3 := by
  rcases mem_hollowKiteEdges.mp he with ⟨a, ha, b, hb, rfl⟩
  rcases Finset.mem_powersetCard.mp ha with ⟨haV₁, ha_card⟩
  rw [Finset.card_insert_of_notMem (insert_inter_of_disjoint hdisj haV₁ hb).1, ha_card]
/-- Every hyperedge $e$ of a Hollow 3D Kite hypergraph contains **exactly 2** vertices of $V_1$
(Appendix C, proof of Corollary 11, line 614: edge reuse number $t_e = 2$). -/
theorem card_inter_left_of_mem_hollowKiteEdges {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M}
    (hdisj : Disjoint V₁ V₂) {e : Finset M} (he : e ∈ hollowKiteEdges V₁ V₂) :
    (e ∩ V₁).card = 2 := by
  rcases mem_hollowKiteEdges.mp he with ⟨a, ha, b, hb, rfl⟩
  rcases Finset.mem_powersetCard.mp ha with ⟨haV₁, ha_card⟩
  rw [(insert_inter_of_disjoint hdisj haV₁ hb).2.1, ha_card]
/-- Equivalently, for every hyperedge $e \in \mathrm{hollowKiteEdges}\,V_1\,V_2$, the number of
vertices $i \in V_1$ with $i \in e$ is 2 (edge reuse number
$t_e = \sum_{i \in V_1} \mathbf{1}\{i \in e\} = 2$, Appendix C line 614). -/
theorem card_filter_mem_of_mem_hollowKiteEdges {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M}
    (hdisj : Disjoint V₁ V₂) {e : Finset M} (he : e ∈ hollowKiteEdges V₁ V₂) :
    (V₁.filter (fun i ↦ i ∈ e)).card = 2 := by
  rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
  exact card_inter_left_of_mem_hollowKiteEdges hdisj he
/-- A Hollow 3D Kite hypergraph on disjoint parts $V_1, V_2$ has $\binom{|V_1|}{2} |V_2|$
hyperedges. -/
theorem card_hollowKiteEdges {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M}
    (hdisj : Disjoint V₁ V₂) :
    (hollowKiteEdges V₁ V₂).card = V₁.card.choose 2 * V₂.card := by
  rw [hollowKiteEdges, Finset.card_image_of_injOn, Finset.card_product, Finset.card_powersetCard]
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h; dsimp at h
  rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
  rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
  dsimp at ha₁ hb₁ ha₂ hb₂
  have h₁ := insert_inter_of_disjoint hdisj (Finset.mem_powersetCard.mp ha₁).1 hb₁
  have h₂ := insert_inter_of_disjoint hdisj (Finset.mem_powersetCard.mp ha₂).1 hb₂
  have ha_eq : a₁ = a₂ := by rw [← h₁.2.1, ← h₂.2.1, h]
  have hb_eq : ({b₁} : Finset M) = {b₂} := by rw [← h₁.2.2, ← h₂.2.2, h]
  exact Prod.ext ha_eq (Finset.singleton_injective hb_eq)
/-- When $|V_1| = 2r + 1$ and $|V_2| = 2r$, the Hollow 3D Kite hypergraph has
$\binom{2r+1}{2} (2r) = 2 r^2 (2r + 1)$ hyperedges (Appendix C, Corollary 11, line 618). -/
theorem card_hollowKiteEdges_eq {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M}
    (hdisj : Disjoint V₁ V₂) {r : ℕ} (hV₁ : V₁.card = 2 * r + 1) (hV₂ : V₂.card = 2 * r) :
    (hollowKiteEdges V₁ V₂).card = 2 * r ^ 2 * (2 * r + 1) := by
  rw [card_hollowKiteEdges hdisj, hV₁, hV₂, Nat.choose_two_right, Nat.add_sub_cancel]
  have hmul : (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega)]; ring

/-! ### Complete Bipartite Graph $K_{A, B}$ and Hollow 3D Kite Star Projections -/

/-- The edge set $\{\{a, b\} : a \in A,\, b \in B\}$ of the complete bipartite graph between vertex
sets $A$ and $B$. -/
def completeBipartiteEdges {M : Type*} [DecidableEq M] (A B : Finset M) : Finset (Finset M) :=
  (A ×ˢ B).image (fun p ↦ ({p.1, p.2} : Finset M))
theorem completeBipartiteEdges_def {M : Type*} [DecidableEq M] (A B : Finset M) :
    completeBipartiteEdges A B = (A ×ˢ B).image (fun p ↦ ({p.1, p.2} : Finset M)) := by rfl
@[simp, grind =]
theorem mem_completeBipartiteEdges {M : Type*} [DecidableEq M] {A B : Finset M} {e : Finset M} :
    e ∈ completeBipartiteEdges A B ↔ ∃ a ∈ A, ∃ b ∈ B, ({a, b} : Finset M) = e := by
  simp only [completeBipartiteEdges, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩
/-- For disjoint sets $A, B$, every edge in `completeBipartiteEdges A B` is a 2-element subset of
$A \cup B$. -/
theorem subset_and_card_two_of_mem_completeBipartiteEdges {M : Type*} [DecidableEq M]
    {A B : Finset M} (hdisj : Disjoint A B) {e : Finset M}
    (he : e ∈ completeBipartiteEdges A B) : e ⊆ A ∪ B ∧ e.card = 2 := by
  rcases mem_completeBipartiteEdges.mp he with ⟨a, ha, b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  refine ⟨fun x hx ↦ ?_, Finset.card_pair hab⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_union_left B ha
  · exact Finset.mem_union_right A hb
/-- For disjoint sets $A, B$, `completeBipartiteEdges A B` has $|A| \cdot |B|$ edges. -/
theorem card_completeBipartiteEdges {M : Type*} [DecidableEq M] {A B : Finset M}
    (hdisj : Disjoint A B) : (completeBipartiteEdges A B).card = A.card * B.card := by
  rw [completeBipartiteEdges, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h; dsimp at h
  rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
  rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
  dsimp at ha₁ hb₁ ha₂ hb₂
  have hab₁ : a₁ ≠ b₁ := fun h' ↦ Finset.disjoint_left.mp hdisj ha₁ (h' ▸ hb₁)
  rcases eq_of_pair_eq_pair hab₁ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (Finset.disjoint_left.mp hdisj ha₁ hb₂)
/-- **Hollow 3D Kite Star Projection (Appendix C, proof of Corollary 11, line 612)**:
For every anchor vertex $i \in V_1$, the projected star graph
$P_{\mathcal{H}, i} = \mathrm{projectedEdges}\,(\mathrm{hollowKiteEdges}\,V_1\,V_2)\,i$ is the
complete bipartite graph between $V_1 \setminus \{i\}$ and $V_2$. -/
theorem projectedEdges_hollowKiteEdges {M : Type*} [DecidableEq M] {V₁ V₂ : Finset M}
    (hdisj : Disjoint V₁ V₂) {i : M} (hi : i ∈ V₁) :
    projectedEdges (hollowKiteEdges V₁ V₂) i = completeBipartiteEdges (V₁.erase i) V₂ := by
  ext e'; rw [mem_projectedEdges, mem_completeBipartiteEdges]
  constructor
  · rintro ⟨e, he, hie, rfl⟩
    rcases mem_hollowKiteEdges.mp he with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_powersetCard.mp ha with ⟨haV₁, ha_card⟩
    have hib : i ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hb)
    have hia : i ∈ a := by
      rcases Finset.mem_insert.mp hie with rfl | hia
      · exact False.elim (hib rfl)
      · exact hia
    have ha_eq : insert i (a.erase i) = a := Finset.insert_erase hia
    have hcard1 : (a.erase i).card = 1 := by rw [Finset.card_erase_of_mem hia, ha_card]
    rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu_eq⟩
    have hu_mem : u ∈ a.erase i := by rw [hu_eq]; exact Finset.mem_singleton_self u
    rcases Finset.mem_erase.mp hu_mem with ⟨hui, hua⟩
    have huV₁ : u ∈ V₁.erase i := Finset.mem_erase.mpr ⟨hui, haV₁ hua⟩
    have ha_pair : a = {i, u} := by rw [← ha_eq, hu_eq]
    have hi_notMem : i ∉ ({u, b} : Finset M) := by simp [hui.symm, hib]
    refine ⟨u, huV₁, b, hb, ?_⟩
    have hins : insert b a = insert i {u, b} := by
      rw [ha_pair, Finset.insert_comm, Finset.pair_comm b u]
    rw [hins, Finset.erase_insert hi_notMem]
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_erase.mp ha with ⟨hai, haV₁⟩
    have ha_pair : ({i, a} : Finset M) ∈ V₁.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair hai.symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hib : i ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hb)
    have hi_notMem : i ∉ ({a, b} : Finset M) := by simp [hai.symm, hib]
    have hins : insert b ({i, a} : Finset M) = insert i {a, b} := by
      rw [Finset.insert_comm, Finset.pair_comm b a]
    refine ⟨insert b {i, a}, mem_hollowKiteEdges.mpr ⟨{i, a}, ha_pair, b, hb, rfl⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_self i {a}), ?_⟩
    rw [hins, Finset.erase_insert hi_notMem]

/-! ### Hamiltonian Decomposition of $K_{2r, 2r}$ into $r$ Hamiltonian Cycles -/

private def bipartiteCycleFun {M : Type*} [DecidableEq M] {A B : Finset M} {r : ℕ}
    (eA : ZMod (2 * r) ≃ {x : M // x ∈ A}) (eB : ZMod (2 * r) ≃ {x : M // x ∈ B})
    (s : Fin r) (j : ZMod (4 * r)) : {x : M // x ∈ A ∪ B} :=
  if j.val % 2 = 0 then
    ⟨(eA ((j.val / 2 : ℕ) : ZMod (2 * r))).1, Finset.mem_union_left B (eA _).2⟩
  else
    ⟨(eB (((j.val / 2 : ℕ) : ZMod (2 * r)) + ((2 * s.val + 1 : ℕ) : ZMod (2 * r)))).1,
      Finset.mem_union_right A (eB _).2⟩
private theorem bipartiteCycleFun_val {M : Type*} [DecidableEq M] {A B : Finset M} {r : ℕ}
    (eA : ZMod (2 * r) ≃ {x : M // x ∈ A}) (eB : ZMod (2 * r) ≃ {x : M // x ∈ B})
    (s : Fin r) (j : ZMod (4 * r)) :
    (bipartiteCycleFun eA eB s j).1 =
      if j.val % 2 = 0 then (eA ((j.val / 2 : ℕ) : ZMod (2 * r))).1
      else (eB (((j.val / 2 : ℕ) : ZMod (2 * r)) + ((2 * s.val + 1 : ℕ) : ZMod (2 * r)))).1 := by
  dsimp [bipartiteCycleFun]; split_ifs <;> rfl
private theorem bipartiteCycleFun_injective {M : Type*} [DecidableEq M] {A B : Finset M}
    (hdisj : Disjoint A B) {r : ℕ} (hr : 1 ≤ r)
    (eA : ZMod (2 * r) ≃ {x : M // x ∈ A}) (eB : ZMod (2 * r) ≃ {x : M // x ∈ B}) (s : Fin r) :
    Function.Injective (bipartiteCycleFun eA eB s) := by
  have : NeZero (2 * r) := ⟨by omega⟩
  have : NeZero (4 * r) := ⟨by omega⟩
  intro i j hij
  have hi_lt : i.val < 4 * r := ZMod.val_lt i
  have hj_lt : j.val < 4 * r := ZMod.val_lt j
  have hval := congrArg Subtype.val hij
  rw [bipartiteCycleFun_val, bipartiteCycleFun_val] at hval
  by_cases hi_par : i.val % 2 = 0 <;> by_cases hj_par : j.val % 2 = 0 <;>
    simp only [hi_par, hj_par, ↓reduceIte] at hval
  · have heA : ((i.val / 2 : ℕ) : ZMod (2 * r)) = ((j.val / 2 : ℕ) : ZMod (2 * r)) :=
      eA.injective (Subtype.ext hval)
    have hdiv := congrArg ZMod.val heA
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hdiv
    exact ZMod.val_injective _ (by omega)
  · exact False.elim (Finset.disjoint_left.mp hdisj (eA _).2 (hval ▸ (eB _).2))
  · exact False.elim (Finset.disjoint_left.mp hdisj (eA _).2 (hval.symm ▸ (eB _).2))
  · have heB : ((i.val / 2 : ℕ) : ZMod (2 * r)) = ((j.val / 2 : ℕ) : ZMod (2 * r)) :=
      add_right_cancel (eB.injective (Subtype.ext hval))
    have hdiv := congrArg ZMod.val heB
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hdiv
    exact ZMod.val_injective _ (by omega)
private theorem mem_cycleEdgeSet_bipartiteCycleFun {M : Type*} [DecidableEq M] {A B : Finset M}
    {r : ℕ} (hr : 1 ≤ r) (eA : ZMod (2 * r) ≃ {x : M // x ∈ A})
    (eB : ZMod (2 * r) ≃ {x : M // x ∈ B}) (s : Fin r) {e : Finset M}
    (he : e ∈ cycleEdgeSet (fun j ↦ (bipartiteCycleFun eA eB s j).1)) :
    ∃ (a b : ZMod (2 * r)), e = {(eA a).1, (eB b).1} ∧
      (b - a = ((2 * s.val + 1 : ℕ) : ZMod (2 * r)) ∨
        b - a = ((2 * s.val : ℕ) : ZMod (2 * r))) := by
  rw [cycleEdgeSet, Finset.mem_image] at he; rcases he with ⟨n, hn, rfl⟩
  rw [Finset.mem_range] at hn
  have : NeZero (2 * r) := ⟨by omega⟩
  have : NeZero (4 * r) := ⟨by omega⟩
  have hn_val : ((n : ℕ) : ZMod (4 * r)).val = n := ZMod.val_natCast_of_lt hn
  have hn1_cast : ((n : ℕ) : ZMod (4 * r)) + 1 = ((n + 1 : ℕ) : ZMod (4 * r)) := by
    push_cast; rfl
  by_cases hpar : n % 2 = 0
  · have hn1_lt : n + 1 < 4 * r := by omega
    have hn1_val : (((n : ℕ) : ZMod (4 * r)) + 1).val = n + 1 := by
      rw [hn1_cast]; exact ZMod.val_natCast_of_lt hn1_lt
    have hpar1 : (n + 1) % 2 ≠ 0 := by omega
    have hdiv1 : (n + 1) / 2 = n / 2 := by omega
    let a : ZMod (2 * r) := ((n / 2 : ℕ) : ZMod (2 * r))
    let b : ZMod (2 * r) := a + ((2 * s.val + 1 : ℕ) : ZMod (2 * r))
    refine ⟨a, b, ?_, Or.inl (by dsimp [b]; ring)⟩
    rw [bipartiteCycleFun_val, bipartiteCycleFun_val, hn_val, hn1_val]
    simp only [hpar, hpar1, ↓reduceIte, hdiv1, a, b]
  · let m : ℕ := n / 2
    let a : ZMod (2 * r) := ((m + 1 : ℕ) : ZMod (2 * r))
    let b : ZMod (2 * r) := ((m : ℕ) : ZMod (2 * r)) + ((2 * s.val + 1 : ℕ) : ZMod (2 * r))
    have hba : b - a = ((2 * s.val : ℕ) : ZMod (2 * r)) := by dsimp [a, b]; push_cast; ring
    refine ⟨a, b, ?_, Or.inr hba⟩
    rcases eq_or_ne (n + 1) (4 * r) with hn1_eq | hn1_ne
    · have hm_eq : m + 1 = 2 * r := by omega
      have ha_zero : a = 0 := by dsimp [a]; rw [hm_eq, ZMod.natCast_self]
      have hn1_val : (((n : ℕ) : ZMod (4 * r)) + 1).val = 0 := by
        rw [hn1_cast, hn1_eq, ZMod.natCast_self, ZMod.val_zero]
      rw [bipartiteCycleFun_val, bipartiteCycleFun_val, hn_val, hn1_val]
      simp only [hpar, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero, ← ha_zero,
        Finset.pair_comm, a, b, m]
    · have hn1_lt : n + 1 < 4 * r := by omega
      have hn1_val : (((n : ℕ) : ZMod (4 * r)) + 1).val = n + 1 := by
        rw [hn1_cast]; exact ZMod.val_natCast_of_lt hn1_lt
      have hpar1 : (n + 1) % 2 = 0 := by omega
      have hdiv1 : (n + 1) / 2 = m + 1 := by omega
      rw [bipartiteCycleFun_val, bipartiteCycleFun_val, hn_val, hn1_val]
      simp only [hpar, hpar1, ↓reduceIte, hdiv1, Finset.pair_comm, a, b, m]
/-- **Hamiltonian Decomposition of $K_{2r, 2r}$ into $r$ Cycles (Appendix C, Corollary 11,
line 614)**:
For any disjoint vertex sets $A, B$ of cardinality $|A| = |B| = 2r$ ($r \ge 1$), 1 copy of the
complete bipartite graph `completeBipartiteEdges A B` on vertex set $A \cup B$ (cardinality $4r$)
admits a Hamiltonian decomposition into $r$ Hamiltonian cycles. -/
theorem exists_hamiltonianDecomposition_completeBipartite {M : Type*} [DecidableEq M]
    {A B : Finset M} (hdisj : Disjoint A B) {r : ℕ} (hr : 1 ≤ r)
    (hA : A.card = 2 * r) (hB : B.card = 2 * r) :
    ∃ C : Fin r → (ZMod (A ∪ B).card ≃ {x : M // x ∈ A ∪ B}),
      IsHamiltonianDecomposition (A ∪ B) (completeBipartiteEdges A B) 1 r C := by
  have : NeZero (2 * r) := ⟨by omega⟩
  have : NeZero (4 * r) := ⟨by omega⟩
  have hAB : (A ∪ B).card = 4 * r := by rw [Finset.card_union_of_disjoint hdisj, hA, hB]; omega
  let eA : ZMod (2 * r) ≃ {x : M // x ∈ A} := Fintype.equivOfCardEq (by simp [hA])
  let eB : ZMod (2 * r) ≃ {x : M // x ∈ B} := Fintype.equivOfCardEq (by simp [hB])
  let zEquiv : ZMod (A ∪ B).card ≃ ZMod (4 * r) := zmodCastEquiv hAB
  let cEquiv : Fin r → (ZMod (4 * r) ≃ {x : M // x ∈ A ∪ B}) := fun s ↦
    Equiv.ofBijective (bipartiteCycleFun eA eB s)
      ((Fintype.bijective_iff_injective_and_card (bipartiteCycleFun eA eB s)).mpr
        ⟨bipartiteCycleFun_injective hdisj hr eA eB s, by simp [hAB]⟩)
  let C : Fin r → (ZMod (A ∪ B).card ≃ {x : M // x ∈ A ∪ B}) := fun s ↦ zEquiv.trans (cEquiv s)
  have hEdgeSet : ∀ s : Fin r, cycleEdgeSet (fun j ↦ (C s j).1) =
      cycleEdgeSet (fun j ↦ (bipartiteCycleFun eA eB s j).1) := by
    intro s; have : NeZero (A ∪ B).card := ⟨by omega⟩
    ext e; rw [mem_cycleEdgeSet, mem_cycleEdgeSet]
    refine ⟨fun ⟨j, h⟩ ↦ ⟨zEquiv j, ?_⟩, fun ⟨j', h⟩ ↦ ⟨zEquiv.symm j', ?_⟩⟩
    · simpa [C, cEquiv, zEquiv, zmodCastEquiv_add_one] using h
    · simpa [C, cEquiv, zEquiv, zmodCastEquiv_add_one] using h
  refine ⟨C, IsHamiltonianPacking.isHamiltonianDecomposition_of_card_eq
    ⟨by omega, fun e he ↦ subset_and_card_two_of_mem_completeBipartiteEdges hdisj he,
      fun s e he ↦ ?_, fun e he ↦ ?_⟩ ?_⟩
  · rw [hEdgeSet s] at he
    rcases mem_cycleEdgeSet_bipartiteCycleFun hr eA eB s he with ⟨a, b, rfl, _⟩
    exact mem_completeBipartiteEdges.mpr ⟨(eA a).1, (eA a).2, (eB b).1, (eB b).2, rfl⟩
  · rcases mem_completeBipartiteEdges.mp he with ⟨x, hxA, y, hyB, rfl⟩
    rw [Finset.card_le_one]; intro s₁ hs₁ s₂ hs₂
    rw [Finset.mem_filter, hEdgeSet] at hs₁ hs₂
    have hdiv : ∀ s : Fin r,
        ({x, y} : Finset M) ∈ cycleEdgeSet (fun j ↦ (bipartiteCycleFun eA eB s j).1) →
        s.val = (eB.symm ⟨y, hyB⟩ - eA.symm ⟨x, hxA⟩).val / 2 := by
      intro s hs
      rcases mem_cycleEdgeSet_bipartiteCycleFun hr eA eB s hs with ⟨a, b, hpair, hdiff⟩
      have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hxA (h ▸ hyB)
      rcases eq_of_pair_eq_pair hxy hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have ha : eA.symm ⟨x, hxA⟩ = a := eA.injective (Subtype.ext (by simpa using hx))
        have hb : eB.symm ⟨y, hyB⟩ = b := eB.injective (Subtype.ext (by simpa using hy))
        rw [ha, hb]
        rcases hdiff with h | h
        · rw [h, ZMod.val_natCast_of_lt (by omega)]; omega
        · rw [h, ZMod.val_natCast_of_lt (by omega)]; omega
      · exact False.elim (Finset.disjoint_left.mp hdisj hxA (hx.symm ▸ (eB b).2))
    exact Fin.ext ((hdiv s₁ hs₁.2).trans (hdiv s₂ hs₂.2).symm)
  · rw [one_mul, card_completeBipartiteEdges hdisj, hA, hB, hAB]; ring

end Papers.arxiv_2601_10697
