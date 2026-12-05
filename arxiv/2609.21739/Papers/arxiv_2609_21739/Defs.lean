module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Neve, Alexey Pokrovskiy, Andrey
   Shapiro, "Range of Clique Counts in Graphs", arXiv:2609.21739,
   https://arxiv.org/abs/2609.21739. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Clique Counts, Transversals, and Clique Sums of Simple Graphs

This module establishes the foundational graph-theoretic definitions and enumeration identities for
the formalization of *Range of Clique Counts in Graphs* by Neve, Pokrovskiy, and Shapiro
(`arXiv:2609.21739`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_21739.cliqueCount`, `Papers.arxiv_2609_21739.indepCount`: total number
  $\gamma(G)$ of cliques (including the empty set and singletons) and total number of independent
  sets in a simple graph $G$, together with isomorphism invariance, complement duality, extremal
  characterizations $n + 1 \le \gamma(G) \le 2^n$, and the disjoint-union formula
  $\gamma(G \oplus \bot_W) = \gamma(G) + |W|$.
* `Papers.arxiv_2609_21739.cliqueCountRange`: the set $\Gamma(n)$ of clique counts attainable by
  $n$-vertex simple graphs, its canonical `Fin n` and universe-polymorphic characterizations,
  injection lower bounds on $|\Gamma(n)|$, and exact small-$n$ evaluations $\Gamma(0) = \{1\}$,
  $\Gamma(1) = \{2\}$, $\Gamma(2) = \{3, 4\}$, and $\Gamma(3) = \{4, 5, 6, 8\}$.
* `Papers.arxiv_2609_21739.IsTransversal`, `Papers.arxiv_2609_21739.transversalEquivPi`,
  `Papers.arxiv_2609_21739.transversalEquivFinTwo`: transversals of indexed set families and
  unique parametrization of transversals of pairwise disjoint parts.
* `Papers.arxiv_2609_21739.cliqueInduceIso`, `Papers.arxiv_2609_21739.cliqueSum`,
  `Papers.arxiv_2609_21739.cliqueCount_cliqueSum`: binary clique sums via `SimpleGraph.glue` and
  the exact identity $\gamma(G_1 \cup_K G_2) + 2^{|K|} = \gamma(G_1) + \gamma(G_2)$.
* `Papers.arxiv_2609_21739.FamilyCliqueSumVertex`, `Papers.arxiv_2609_21739.familyCliqueSum`,
  `Papers.arxiv_2609_21739.familyCliqueSumIsoSucc`,
  `Papers.arxiv_2609_21739.cliqueCount_familyCliqueSum`: $w$-fold clique sums along a common
  $m$-clique, inductive decomposition via binary `cliqueSum`, vertex count formula, and the exact
  identity $\gamma(H) + (w - 1) 2^m = \sum_{i=1}^w \gamma(H_i)$ for $w \ge 1$.

## Source correspondence

* Section 1 (Introduction, line 104): definitions of $\gamma(G)$ and $\Gamma(n)$, sharp extremal
  bounds $n + 1 \le \gamma(G) \le 2^n$, and discrete gap near $2^n$ illustrated at $n = 3$.
* Section 2 (Notation and Outline of Proof, line 124): transversals of pairwise disjoint vertex
  sets and binary clique sums identifying $k$-cliques.
* Section 4 (Proof of Main Theorem, lines 366–370): $w$-fold clique sum along $m$-cliques, vertex
  count $N = m + \sum_i (|V(H_i)| - m)$, clique overcounting identity subtracting $(w - 1) 2^m$,
  and addition of $n - N$ isolated vertices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21739

open scoped Finset

/-! ### 1. Clique Count and Independent-Set Count -/

/-- The total number $\gamma(G)$ of cliques in a simple graph $G$, counting all vertex subsets
(including $\emptyset$ and singletons) that induce a complete subgraph. -/
noncomputable def cliqueCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Set V // G.IsClique s}

lemma cliqueCount_def {V : Type*} (G : SimpleGraph V) :
    cliqueCount G = Nat.card {s : Set V // G.IsClique s} := by rfl

/-- The total number of independent sets in a simple graph $G$. -/
noncomputable def indepCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Set V // G.IsIndepSet s}

lemma indepCount_def {V : Type*} (G : SimpleGraph V) :
    indepCount G = Nat.card {s : Set V // G.IsIndepSet s} := by rfl

/-- On a finite vertex type with decidable equality and decidable adjacency, `cliqueCount G` equals
the number of finite subsets of vertices that form cliques in `G`. -/
@[simp low, grind =]
theorem cliqueCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueCount G = #(Finset.univ.filter fun s : Finset V ↦ G.IsClique (s : Set V)) := by
  let e : {s : Finset V // s ∈ Finset.univ.filter fun s : Finset V ↦ G.IsClique (s : Set V)} ≃
      {s : Set V // G.IsClique s} :=
    Equiv.ofBijective
      (fun t ↦ ⟨(t.1 : Set V), (Finset.mem_filter.mp t.2).2⟩)
      ⟨fun t₁ t₂ h ↦ Subtype.ext (Finset.coe_injective (congrArg Subtype.val h)),
        fun ⟨s, hs⟩ ↦
          let t := (Set.toFinite s).toFinset
          have ht : (t : Set V) = s := Set.Finite.coe_toFinset (Set.toFinite s)
          ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm ▸ hs⟩⟩, Subtype.ext ht⟩⟩
  rw [cliqueCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- On a finite vertex type with decidable equality and decidable adjacency, `indepCount G` equals
the number of finite subsets of vertices that form independent sets in `G`. -/
@[simp low, grind =]
theorem indepCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepCount G = #(Finset.univ.filter fun s : Finset V ↦ G.IsIndepSet (s : Set V)) := by
  let e : {s : Finset V // s ∈ Finset.univ.filter fun s : Finset V ↦ G.IsIndepSet (s : Set V)} ≃
      {s : Set V // G.IsIndepSet s} :=
    Equiv.ofBijective
      (fun t ↦ ⟨(t.1 : Set V), (Finset.mem_filter.mp t.2).2⟩)
      ⟨fun t₁ t₂ h ↦ Subtype.ext (Finset.coe_injective (congrArg Subtype.val h)),
        fun ⟨s, hs⟩ ↦
          let t := (Set.toFinite s).toFinset
          have ht : (t : Set V) = s := Set.Finite.coe_toFinset (Set.toFinite s)
          ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm ▸ hs⟩⟩, Subtype.ext ht⟩⟩
  rw [indepCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma isClique_image_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {s : Set V} (hs : G.IsClique s) : H.IsClique (e '' s) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  exact e.map_adj_iff.mpr (hs hu hv fun huv ↦ hne (congrArg e huv))

/-- Isomorphic simple graphs have the same clique count. -/
theorem cliqueCount_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cliqueCount G = cliqueCount H := by
  refine Nat.card_congr
    { toFun := fun s ↦ ⟨e '' s.1, isClique_image_iso e s.2⟩
      invFun := fun t ↦ ⟨e.symm '' t.1, isClique_image_iso e.symm t.2⟩
      left_inv := fun s ↦ Subtype.ext (by ext x; simp)
      right_inv := fun t ↦ Subtype.ext (by ext y; simp) }

/-- Cliques in the complement graph $G^{\mathrm{c}}$ correspond bijectively to independent sets in
$G$. -/
@[simp]
theorem cliqueCount_compl {V : Type*} (G : SimpleGraph V) :
    cliqueCount Gᶜ = indepCount G := by
  rw [cliqueCount_def, indepCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ G.isClique_compl)

/-- Independent sets in the complement graph $G^{\mathrm{c}}$ correspond bijectively to cliques in
$G$. -/
@[simp]
theorem indepCount_compl {V : Type*} (G : SimpleGraph V) :
    indepCount Gᶜ = cliqueCount G := by
  rw [← cliqueCount_compl, compl_compl]

/-- Isomorphic simple graphs have the same independent-set count. -/
theorem indepCount_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    indepCount G = indepCount H := by
  have ec : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by simp [SimpleGraph.compl_adj, e.map_adj_iff] }
  rw [← cliqueCount_compl, ← cliqueCount_compl, cliqueCount_congr ec]

/-- Adding edges to a finite graph can only increase or preserve its clique count. -/
theorem cliqueCount_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    cliqueCount G ≤ cliqueCount H := by
  classical
  have := Fintype.ofFinite V
  rw [cliqueCount_eq_card_filter, cliqueCount_eq_card_filter]
  exact Finset.card_le_card fun s hs ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.mono h⟩

private def smallCliquesFinset (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  insert ∅ (Finset.univ.image fun v : V ↦ ({v} : Finset V))

private lemma mem_smallCliquesFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V} :
    s ∈ smallCliquesFinset V ↔ #s ≤ 1 := by
  simp only [smallCliquesFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | ⟨v, rfl⟩) <;> simp
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inr ⟨v, rfl⟩

private lemma card_smallCliquesFinset (V : Type*) [Fintype V] [DecidableEq V] :
    #(smallCliquesFinset V) = Fintype.card V + 1 := by
  rw [smallCliquesFinset, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h, Finset.card_univ]

private lemma smallCliquesFinset_subset_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    smallCliquesFinset V ⊆ Finset.univ.filter fun s : Finset V ↦ G.IsClique (s : Set V) := by
  intro s hs
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hle : #s ≤ 1 := mem_smallCliquesFinset_iff.mp hs
  refine SimpleGraph.IsClique.of_subsingleton ?_
  intro u hu v hv
  exact Finset.card_le_one.mp hle u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv)

/-- Every finite graph $G$ on $V$ has at least $|V| + 1$ cliques (namely $\emptyset$ and the
$|V|$ singletons). -/
theorem card_add_one_le_cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V + 1 ≤ cliqueCount G := by
  classical
  rw [cliqueCount_eq_card_filter, ← card_smallCliquesFinset V]
  exact Finset.card_le_card (smallCliquesFinset_subset_cliques G)

/-- Every finite graph $G$ on $V$ has at most $2^{|V|}$ cliques. -/
theorem cliqueCount_le_two_pow_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueCount G ≤ 2 ^ Fintype.card V := by
  classical
  rw [cliqueCount_eq_card_filter]
  calc
    #(Finset.univ.filter fun s : Finset V ↦ G.IsClique (s : Set V))
      ≤ #(Finset.univ : Finset (Finset V)) := Finset.card_filter_le _ _
    _ = 2 ^ Fintype.card V := by rw [Finset.card_univ, Fintype.card_finset]

/-- The edgeless graph on a finite vertex type $V$ has exactly $|V| + 1$ cliques. -/
@[simp]
theorem cliqueCount_bot (V : Type*) [Fintype V] :
    cliqueCount (⊥ : SimpleGraph V) = Fintype.card V + 1 := by
  classical
  rw [cliqueCount_eq_card_filter, ← card_smallCliquesFinset V]
  congr 1
  ext s
  rw [Finset.mem_filter, mem_smallCliquesFinset_iff]
  simp [SimpleGraph.isClique_bot_iff, Set.Subsingleton, Finset.card_le_one]

/-- The complete graph on a finite vertex type $V$ has $2^{|V|}$ cliques. -/
@[simp]
theorem cliqueCount_top (V : Type*) [Fintype V] :
    cliqueCount (⊤ : SimpleGraph V) = 2 ^ Fintype.card V := by
  classical
  rw [cliqueCount_eq_card_filter]
  have htop : (Finset.univ.filter fun s : Finset V ↦ (⊤ : SimpleGraph V).IsClique (s : Set V)) =
      Finset.univ := Finset.filter_true_of_mem fun s _ ↦ @SimpleGraph.IsClique.top V (s : Set V)
  rw [htop, Finset.card_univ, Fintype.card_finset]

/-- A finite graph $G$ attains the minimum clique count $|V| + 1$ if and only if $G$ is edgeless. -/
@[simp]
theorem cliqueCount_eq_card_add_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueCount G = Fintype.card V + 1 ↔ G = ⊥ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cliqueCount_bot V⟩
  rw [cliqueCount_eq_card_filter, ← card_smallCliquesFinset V] at h
  have heq : (Finset.univ.filter fun s : Finset V ↦ G.IsClique (s : Set V)) =
      smallCliquesFinset V :=
    (Finset.eq_of_subset_of_card_le (smallCliquesFinset_subset_cliques G) h.le).symm
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hmem : ({u, v} : Finset V) ∈
      Finset.univ.filter fun s : Finset V ↦ G.IsClique (s : Set V) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
    exact fun _ ↦ hadj
  rw [heq, mem_smallCliquesFinset_iff, Finset.card_pair hadj.ne] at hmem
  omega

/-- A finite graph $G$ attains the maximum clique count $2^{|V|}$ if and only if $G$ is complete. -/
@[simp]
theorem cliqueCount_eq_two_pow_card_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueCount G = 2 ^ Fintype.card V ↔ G = ⊤ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cliqueCount_top V⟩
  rw [cliqueCount_eq_card_filter, ← Fintype.card_finset, ← Finset.card_univ,
    Finset.card_filter_eq_iff] at h
  have huniv := h (Finset.univ : Finset V) (Finset.mem_univ _)
  rwa [Finset.coe_univ, SimpleGraph.isClique_univ] at huniv

private lemma image_filter_mem_eq_of_subset_range {α β : Type*} [Fintype α]
    [DecidableEq β] {f : α → β} {s : Finset β} (hs : (s : Set β) ⊆ Set.range f) :
    (Finset.univ.filter fun a : α ↦ f a ∈ s).image f = s := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hb, hEq⟩ ↦ hEq ▸ hb, fun hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs (Finset.mem_coe.mpr hb)
  exact ⟨a, hb, rfl⟩

/-- In the disjoint sum $G \oplus H$ of two finite simple graphs, every nonempty clique lies wholly
in $G$ or wholly in $H$, while $\emptyset$ is counted once on the left and twice on the right:
$\gamma(G \oplus H) + 1 = \gamma(G) + \gamma(H)$. -/
theorem cliqueCount_sum_add_one {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    cliqueCount (G ⊕g H) + 1 = cliqueCount G + cliqueCount H := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  let S := Finset.univ.filter fun s : Finset (V ⊕ W) ↦ (G ⊕g H).IsClique (s : Set (V ⊕ W))
  let S₁ := Finset.univ.filter fun s : Finset V ↦ G.IsClique (s : Set V)
  let S₂ := Finset.univ.filter fun s : Finset W ↦ H.IsClique (s : Set W)
  let A := S₁.image fun s ↦ s.image (Sum.inl : V → V ⊕ W)
  let B := S₂.image fun s ↦ s.image (Sum.inr : W → V ⊕ W)
  have hA : #A = #S₁ := Finset.card_image_of_injective _
    (Finset.image_injective Sum.inl_injective)
  have hB : #B = #S₂ := Finset.card_image_of_injective _
    (Finset.image_injective Sum.inr_injective)
  have hunion : A ∪ B = S := by
    ext s
    simp only [A, B, S, S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩)
      · rw [Finset.coe_image]
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
        exact SimpleGraph.sum_adj_inl.mpr (hs₁ hu hv fun h ↦ hne (congrArg Sum.inl h))
      · rw [Finset.coe_image]
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
        exact SimpleGraph.sum_adj_inr.mpr (hs₂ hu hv fun h ↦ hne (congrArg Sum.inr h))
    · by_cases hinr : ∃ w : W, Sum.inr w ∈ s
      · obtain ⟨w₀, hw₀⟩ := hinr
        have hsubR : (s : Set (V ⊕ W)) ⊆ Set.range Sum.inr := by
          rintro (v | w) hv
          · exact False.elim (SimpleGraph.not_adj_sum_inl_inr v w₀
              (hs hv (Finset.mem_coe.mpr hw₀) Sum.inl_ne_inr))
          · exact ⟨w, rfl⟩
        refine Or.inr ⟨Finset.univ.filter fun w : W ↦ Sum.inr w ∈ s, ?_,
          image_filter_mem_eq_of_subset_range hsubR⟩
        rintro u hu v hv hne
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact SimpleGraph.sum_adj_inr.mp
          (hs (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (Sum.inr_injective.ne hne))
      · push Not at hinr
        have hsubL : (s : Set (V ⊕ W)) ⊆ Set.range Sum.inl := by
          rintro (v | w) hv
          · exact ⟨v, rfl⟩
          · exact False.elim (hinr w (Finset.mem_coe.mp hv))
        refine Or.inl ⟨Finset.univ.filter fun v : V ↦ Sum.inl v ∈ s, ?_,
          image_filter_mem_eq_of_subset_range hsubL⟩
        rintro u hu v hv hne
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact SimpleGraph.sum_adj_inl.mp
          (hs (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (Sum.inl_injective.ne hne))
  have hinter : A ∩ B = {∅} := by
    ext s
    simp only [A, B, S₁, S₂, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨s₁, _, rfl⟩, ⟨s₂, _, heq⟩⟩
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hx' : x ∈ s₂.image (Sum.inr : W → V ⊕ W) := heq ▸ hx
      rw [Finset.mem_image] at hx hx'
      obtain ⟨v, _, rfl⟩ := hx
      obtain ⟨w, _, hw⟩ := hx'
      exact Sum.inl_ne_inr hw.symm
    · rintro rfl
      exact ⟨⟨∅, by simp, by simp⟩, ⟨∅, by simp, by simp⟩⟩
  rw [cliqueCount_eq_card_filter, cliqueCount_eq_card_filter, cliqueCount_eq_card_filter]
  change #S + 1 = #S₁ + #S₂
  have hcard := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, Finset.card_singleton, hA, hB] at hcard
  exact hcard

/-- Adding a disjoint edgeless graph on $W$ (isolated vertices) increases the clique count by
$|W|$. -/
@[simp]
theorem cliqueCount_sum_bot {V W : Type*} [Finite V] [Fintype W] (G : SimpleGraph V) :
    cliqueCount (G ⊕g (⊥ : SimpleGraph W)) = cliqueCount G + Fintype.card W := by
  have h := cliqueCount_sum_add_one G (⊥ : SimpleGraph W)
  rw [cliqueCount_bot] at h
  omega

/-! ### 2. Range of Attainable Clique Counts $\Gamma(n)$ -/

/-- The set $\Gamma(n)$ of clique counts attainable by simple graphs on $n$ vertices. -/
def cliqueCountRange (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ cliqueCount G = k}

lemma cliqueCountRange_def (n : ℕ) :
    cliqueCountRange n =
      {k : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ cliqueCount G = k} := by rfl

private def transportSimpleGraph {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W :=
  SimpleGraph.comap e.symm G

private def transportSimpleGraphIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    G ≃g transportSimpleGraph e G where
  toEquiv := e
  map_rel_iff' := by simp [transportSimpleGraph]

/-- An integer $k$ belongs to $\Gamma(n)$ if and only if $k = \gamma(G)$ for some simple graph $G$
on `Fin n`. -/
@[simp, grind =]
theorem mem_cliqueCountRange_iff {n k : ℕ} :
    k ∈ cliqueCountRange n ↔ ∃ G : SimpleGraph (Fin n), cliqueCount G = k := by
  refine ⟨?_, fun ⟨G, hG⟩ ↦ ⟨Fin n, inferInstance, G, Fintype.card_fin n, hG⟩⟩
  rintro ⟨V, hV, G, hcard, rfl⟩
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  exact ⟨transportSimpleGraph e G, (cliqueCount_congr (transportSimpleGraphIso e G)).symm⟩

/-- Universe-polymorphic characterization of membership in $\Gamma(n)$. -/
theorem mem_cliqueCountRange_iff_univ.{u} {n k : ℕ} :
    k ∈ cliqueCountRange n ↔
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ cliqueCount G = k := by
  rw [mem_cliqueCountRange_iff]
  constructor
  · rintro ⟨G, rfl⟩
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    refine ⟨ULift.{u} (Fin n), inferInstance, transportSimpleGraph e G, ?_, ?_⟩
    · rw [Fintype.card_ulift, Fintype.card_fin]
    · exact (cliqueCount_congr (transportSimpleGraphIso e G)).symm
  · rintro ⟨V, hV, G, hcard, rfl⟩
    classical
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
    exact ⟨transportSimpleGraph e G, (cliqueCount_congr (transportSimpleGraphIso e G)).symm⟩

/-- Every attainable clique count on $n$ vertices lies in the closed interval $[n + 1, 2^n]$. -/
theorem cliqueCountRange_subset_Icc (n : ℕ) :
    cliqueCountRange n ⊆ Set.Icc (n + 1) (2 ^ n) := by
  intro k hk
  obtain ⟨G, rfl⟩ := mem_cliqueCountRange_iff.mp hk
  refine ⟨?_, ?_⟩
  · simpa [Fintype.card_fin] using card_add_one_le_cliqueCount G
  · simpa [Fintype.card_fin] using cliqueCount_le_two_pow_card G

/-- The set $\Gamma(n)$ of attainable clique counts on $n$ vertices is finite. -/
theorem cliqueCountRange_finite (n : ℕ) : (cliqueCountRange n).Finite :=
  (Set.finite_Icc (n + 1) (2 ^ n)).subset (cliqueCountRange_subset_Icc n)

/-- The minimum clique count $n + 1$ belongs to $\Gamma(n)$ (attained by the edgeless graph). -/
theorem add_one_mem_cliqueCountRange (n : ℕ) : n + 1 ∈ cliqueCountRange n :=
  mem_cliqueCountRange_iff.mpr ⟨⊥, by simp⟩

/-- The maximum clique count $2^n$ belongs to $\Gamma(n)$ (attained by the complete graph). -/
theorem two_pow_mem_cliqueCountRange (n : ℕ) : 2 ^ n ∈ cliqueCountRange n :=
  mem_cliqueCountRange_iff.mpr ⟨⊤, by simp⟩

/-- Any family of $n$-vertex graphs on `Fin n` with pairwise distinct clique counts bounds
`Nat.card (cliqueCountRange n)` from below. -/
theorem card_le_natCard_cliqueCountRange_of_injective {α : Type*} {n : ℕ}
    (G : α → SimpleGraph (Fin n)) (hG : Function.Injective (fun x ↦ cliqueCount (G x))) :
    Nat.card α ≤ Nat.card (cliqueCountRange n) := by
  have : Finite (cliqueCountRange n) := (cliqueCountRange_finite n).to_subtype
  refine Nat.card_le_card_of_injective
    (fun x ↦ ⟨cliqueCount (G x), mem_cliqueCountRange_iff.mpr ⟨G x, rfl⟩⟩) ?_
  intro x y hxy
  exact hG (congrArg Subtype.val hxy)

/-- `Set.ncard` companion to `card_le_natCard_cliqueCountRange_of_injective`. -/
theorem card_le_ncard_cliqueCountRange_of_injective {α : Type*} {n : ℕ}
    (G : α → SimpleGraph (Fin n)) (hG : Function.Injective (fun x ↦ cliqueCount (G x))) :
    Nat.card α ≤ (cliqueCountRange n).ncard := by
  rw [Set.ncard_def]
  exact card_le_natCard_cliqueCountRange_of_injective G hG

/-- Any family of $n$-vertex graphs (on arbitrary finite vertex types of cardinality $n$) with
pairwise distinct clique counts bounds `Nat.card (cliqueCountRange n)` from below. -/
theorem card_le_natCard_cliqueCountRange_of_injective_family.{u} {α : Type*} {n : ℕ}
    {V : α → Type u} [∀ x, Fintype (V x)] (hV : ∀ x, Fintype.card (V x) = n)
    (G : ∀ x, SimpleGraph (V x)) (hG : Function.Injective (fun x ↦ cliqueCount (G x))) :
    Nat.card α ≤ Nat.card (cliqueCountRange n) := by
  have : Finite (cliqueCountRange n) := (cliqueCountRange_finite n).to_subtype
  refine Nat.card_le_card_of_injective
    (fun x ↦ ⟨cliqueCount (G x),
      mem_cliqueCountRange_iff_univ.mpr ⟨V x, inferInstance, G x, hV x, rfl⟩⟩) ?_
  intro x y hxy
  exact hG (congrArg Subtype.val hxy)

/-- `Set.ncard` companion to `card_le_natCard_cliqueCountRange_of_injective_family`. -/
theorem card_le_ncard_cliqueCountRange_of_injective_family.{u} {α : Type*} {n : ℕ}
    {V : α → Type u} [∀ x, Fintype (V x)] (hV : ∀ x, Fintype.card (V x) = n)
    (G : ∀ x, SimpleGraph (V x)) (hG : Function.Injective (fun x ↦ cliqueCount (G x))) :
    Nat.card α ≤ (cliqueCountRange n).ncard := by
  rw [Set.ncard_def]
  exact card_le_natCard_cliqueCountRange_of_injective_family hV G hG

/-- On $0$ vertices, the unique attainable clique count is $1$ (the empty clique). -/
theorem cliqueCountRange_zero : cliqueCountRange 0 = {1} := by
  ext k
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have h := cliqueCountRange_subset_Icc 0 hk
    simp only [Set.mem_Icc, zero_add, pow_zero] at h
    exact Set.mem_singleton_iff.mpr (by omega)
  · rw [Set.mem_singleton_iff] at hk
    subst hk
    exact add_one_mem_cliqueCountRange 0

/-- On $1$ vertex, the unique attainable clique count is $2$. -/
theorem cliqueCountRange_one : cliqueCountRange 1 = {2} := by
  ext k
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have h := cliqueCountRange_subset_Icc 1 hk
    simp only [Set.mem_Icc, pow_one] at h
    exact Set.mem_singleton_iff.mpr (by omega)
  · rw [Set.mem_singleton_iff] at hk
    subst hk
    exact add_one_mem_cliqueCountRange 1

/-- On $2$ vertices, the attainable clique counts are $3$ and $4$. -/
theorem cliqueCountRange_two : cliqueCountRange 2 = {3, 4} := by
  ext k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · have h := cliqueCountRange_subset_Icc 2 hk
    simp only [Set.mem_Icc] at h
    omega
  · rintro (rfl | rfl)
    · exact add_one_mem_cliqueCountRange 2
    · exact two_pow_mem_cliqueCountRange 2

/-- No $3$-vertex simple graph has exactly $7$ cliques: any non-complete $3$-vertex graph misses at
least one edge $\{u, v\}$, ruling out both $\{u, v\}$ and the full $3$-vertex set. -/
theorem seven_notMem_cliqueCountRange_three : 7 ∉ cliqueCountRange 3 := by
  rw [mem_cliqueCountRange_iff]
  rintro ⟨G, h7⟩
  classical
  have hne_top : G ≠ ⊤ := by
    intro htop
    rw [htop, cliqueCount_top, Fintype.card_fin] at h7
    omega
  have hnot_univ : ¬ G.IsClique (Set.univ : Set (Fin 3)) := by
    rwa [SimpleGraph.isClique_univ]
  rw [SimpleGraph.not_isClique_iff] at hnot_univ
  obtain ⟨⟨u, _⟩, ⟨v, _⟩, huv_sub, hnadj⟩ := hnot_univ
  have huv : u ≠ v := fun h ↦ huv_sub (Subtype.ext h)
  have hnot_pair : ¬ G.IsClique (({u, v} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro hcl
    exact hnadj (hcl (by simp) (by simp) huv)
  have hnot_all : ¬ G.IsClique ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
    rwa [Finset.coe_univ, SimpleGraph.isClique_univ]
  have hpair_ne_univ : ({u, v} : Finset (Fin 3)) ≠ Finset.univ := by
    intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at hc
    omega
  let bad : Finset (Finset (Fin 3)) := {{u, v}, Finset.univ}
  have hsub : (Finset.univ.filter fun s : Finset (Fin 3) ↦ G.IsClique (s : Set (Fin 3))) ⊆
      Finset.univ \ bad := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [bad, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hnot_pair hs.2
    · exact hnot_all hs.2
  have hle : cliqueCount G ≤ 6 := by
    rw [cliqueCount_eq_card_filter]
    have hcard_bad : #bad = 2 := Finset.card_pair hpair_ne_univ
    have hsdiff : #(Finset.univ \ bad) = #(Finset.univ : Finset (Finset (Fin 3))) - #bad := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    have huniv_card : #(Finset.univ : Finset (Finset (Fin 3))) = 8 := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      decide
    have hle' := Finset.card_le_card hsub
    omega
  omega

/-- On $3$ vertices, the attainable clique counts are $\{4, 5, 6, 8\}$, exhibiting the discrete gap
at $7 = 2^3 - 1$. -/
theorem cliqueCountRange_three : cliqueCountRange 3 = {4, 5, 6, 8} := by
  ext k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · have h := cliqueCountRange_subset_Icc 3 hk
    have h7 : k ≠ 7 := by rintro rfl; exact seven_notMem_cliqueCountRange_three hk
    simp only [Set.mem_Icc] at h
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact add_one_mem_cliqueCountRange 3
    · rw [mem_cliqueCountRange_iff_univ]
      refine ⟨Fin 2 ⊕ Fin 1, inferInstance, (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1)),
        by simp, ?_⟩
      simp
    · rw [mem_cliqueCountRange_iff]
      refine ⟨SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)), ?_⟩
      rw [cliqueCount_eq_card_filter]
      decide
    · exact two_pow_mem_cliqueCountRange 3

/-! ### 3. Transversals of Indexed Vertex Families -/

/-- A subset $T \subseteq V$ is a transversal of an indexed family $P : \iota \to \mathrm{Set}\, V$
if $T \subseteq \bigcup_i P_i$ and $|T \cap P_i| = 1$ for every index $i$. -/
def IsTransversal {V ι : Type*} (P : ι → Set V) (T : Set V) : Prop :=
  T ⊆ (⋃ i, P i) ∧ ∀ i, (T ∩ P i).ncard = 1

lemma isTransversal_def {V ι : Type*} (P : ι → Set V) (T : Set V) :
    IsTransversal P T = (T ⊆ (⋃ i, P i) ∧ ∀ i, (T ∩ P i).ncard = 1) := by rfl

@[simp, grind =]
theorem isTransversal_iff {V ι : Type*} {P : ι → Set V} {T : Set V} :
    IsTransversal P T ↔ T ⊆ (⋃ i, P i) ∧ ∀ i, (T ∩ P i).ncard = 1 := by rfl

/-- `Finset` characterization of `IsTransversal` for a finitely indexed family of finite vertex
subsets. -/
theorem isTransversal_finset_iff {V ι : Type*} [Fintype ι] [DecidableEq V]
    (P : ι → Finset V) (T : Finset V) :
    IsTransversal (fun i ↦ (P i : Set V)) (T : Set V) ↔
      T ⊆ Finset.univ.biUnion P ∧ ∀ i, #(T ∩ P i) = 1 := by
  rw [isTransversal_iff]
  apply and_congr
  · rw [← Finset.coe_subset, Finset.coe_biUnion]
    simp
  · refine forall_congr' fun i ↦ ?_
    rw [← Finset.coe_inter, Set.ncard_coe_finset]

private lemma range_choice_inter_eq_singleton {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) {α : ι → Type*} (e : ∀ i, α i ≃ P i)
    (v : ∀ i, α i) (i : ι) :
    (Set.range fun j ↦ (e j (v j)).1) ∩ P i = {(e i (v i)).1} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨⟨j, rfl⟩, hxi⟩
    by_cases hji : j = i
    · subst hji; rfl
    · exact False.elim (Set.disjoint_left.mp (@hP j i hji) (e j (v j)).2 hxi)
  · subst hx
    exact ⟨⟨i, rfl⟩, (e i (v i)).2⟩

/-- Given pairwise disjoint sets $P_i$ parametrized by bijections $e_i : \alpha_i \simeq P_i$, every
choice function $v : \prod_i \alpha_i$ defines a transversal $\{e_i(v_i) : i \in \iota\}$. -/
theorem isTransversal_range {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) {α : ι → Type*} (e : ∀ i, α i ≃ P i)
    (v : ∀ i, α i) :
    IsTransversal P (Set.range fun i ↦ (e i (v i)).1) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, (e i (v i)).2⟩
  · rw [range_choice_inter_eq_singleton hP e v i, Set.ncard_singleton]

/-- Different choice functions $v : \prod_i \alpha_i$ determine distinct transversal subsets of
pairwise disjoint sets $P_i$. -/
theorem range_choice_injective {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) {α : ι → Type*} (e : ∀ i, α i ≃ P i) :
    Function.Injective (fun v : (∀ i, α i) ↦ Set.range fun i ↦ (e i (v i)).1) := by
  intro v₁ v₂ hEq
  dsimp only at hEq
  funext i
  have hinter : (Set.range fun j ↦ (e j (v₁ j)).1) ∩ P i =
      (Set.range fun j ↦ (e j (v₂ j)).1) ∩ P i := by rw [hEq]
  rw [range_choice_inter_eq_singleton hP e v₁ i,
    range_choice_inter_eq_singleton hP e v₂ i, Set.singleton_eq_singleton_iff] at hinter
  exact (e i).injective (Subtype.ext hinter)

/-- Every transversal $T$ of pairwise disjoint sets $P_i$ has the unique form
$\{e_i(v_i) : i \in \iota\}$ for a single choice function $v : \prod_i \alpha_i$. -/
theorem existsUnique_choice_of_isTransversal {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) {α : ι → Type*} (e : ∀ i, α i ≃ P i)
    {T : Set V} (hT : IsTransversal P T) :
    ∃! v : ∀ i, α i, T = Set.range fun i ↦ (e i (v i)).1 := by
  have hex : ∀ i, ∃ x : V, T ∩ P i = {x} := fun i ↦ Set.ncard_eq_one.mp (hT.2 i)
  choose x hx using hex
  have hxP : ∀ i, x i ∈ P i := fun i ↦ by
    have hmem : x i ∈ T ∩ P i := by rw [hx i]; exact Set.mem_singleton _
    exact hmem.2
  have hxT : ∀ i, x i ∈ T := fun i ↦ by
    have hmem : x i ∈ T ∩ P i := by rw [hx i]; exact Set.mem_singleton _
    exact hmem.1
  let v : ∀ i, α i := fun i ↦ (e i).symm ⟨x i, hxP i⟩
  have hv_val : ∀ i, (e i (v i)).1 = x i := fun i ↦
    congrArg Subtype.val ((e i).apply_symm_apply ⟨x i, hxP i⟩)
  have hTeq : T = Set.range fun i ↦ (e i (v i)).1 := by
    ext y
    simp only [Set.mem_range, hv_val]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · obtain ⟨i, hyP⟩ := Set.mem_iUnion.mp (hT.1 hy)
      have hy_inter : y ∈ T ∩ P i := ⟨hy, hyP⟩
      rw [hx i, Set.mem_singleton_iff] at hy_inter
      exact ⟨i, hy_inter.symm⟩
    · rintro ⟨i, rfl⟩
      exact hxT i
  exact ⟨v, hTeq, fun _ hv' ↦ range_choice_injective hP e (hv'.symm.trans hTeq)⟩

/-- Explicit bijection between choice functions $\prod_i \alpha_i$ and transversals of a pairwise
disjoint family $P : \iota \to \mathrm{Set}\, V$. -/
noncomputable def transversalEquivPi {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) {α : ι → Type*} (e : ∀ i, α i ≃ P i) :
    (∀ i, α i) ≃ {T : Set V // IsTransversal P T} :=
  Equiv.ofBijective (fun v ↦ ⟨Set.range fun i ↦ (e i (v i)).1, isTransversal_range hP e v⟩)
    ⟨fun _ _ h ↦ range_choice_injective hP e (congrArg Subtype.val h),
      fun ⟨_, hT⟩ ↦
        let ⟨v, hv, _⟩ := existsUnique_choice_of_isTransversal hP e hT
        ⟨v, Subtype.ext hv.symm⟩⟩

@[simp, grind =]
lemma transversalEquivPi_apply_coe {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) {α : ι → Type*} (e : ∀ i, α i ≃ P i)
    (v : ∀ i, α i) :
    (transversalEquivPi hP e v : Set V) = Set.range fun i ↦ (e i (v i)).1 := by rfl

/-- Specialization of `isTransversal_range` to $2$-element parts parametrized by `Fin 2`. -/
theorem isTransversal_range_fin_two {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) (e : ∀ i, Fin 2 ≃ P i) (v : ι → Fin 2) :
    IsTransversal P (Set.range fun i ↦ (e i (v i)).1) :=
  isTransversal_range hP e v

/-- Specialization of `existsUnique_choice_of_isTransversal` to $2$-element parts parametrized by
`Fin 2`. -/
theorem existsUnique_fin_two_of_isTransversal {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) (e : ∀ i, Fin 2 ≃ P i)
    {T : Set V} (hT : IsTransversal P T) :
    ∃! v : ι → Fin 2, T = Set.range fun i ↦ (e i (v i)).1 :=
  existsUnique_choice_of_isTransversal hP e hT

/-- Explicit bijection between binary vectors `ι → Fin 2` and transversals of pairwise disjoint
$2$-element parts $P_i$. -/
noncomputable def transversalEquivFinTwo {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) (e : ∀ i, Fin 2 ≃ P i) :
    (ι → Fin 2) ≃ {T : Set V // IsTransversal P T} :=
  transversalEquivPi hP e

/-- Explicit bijection between Boolean vectors `ι → Bool` and transversals of pairwise disjoint
$2$-element parts $P_i$. -/
noncomputable def transversalEquivBool {V ι : Type*} {P : ι → Set V}
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j)) (e : ∀ i, Bool ≃ P i) :
    (ι → Bool) ≃ {T : Set V // IsTransversal P T} :=
  transversalEquivPi hP e

/-! ### 4. Binary Clique Sums -/

section BinaryCliqueSum

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {K₁ : Set V₁} {K₂ : Set V₂}

/-- Any bijection $e : K_1 \simeq K_2$ between cliques $K_1 \subseteq V_1$ of $G_1$ and
$K_2 \subseteq V_2$ of $G_2$ is an isomorphism of induced subgraphs
$G_1[K_1] \simeq_{\mathrm{g}} G_2[K_2]$. -/
def cliqueInduceIso (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    G₁.induce K₁ ≃g G₂.induce K₂ where
  toEquiv := e
  map_rel_iff' := fun {x y} ↦ by
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · exact hK₁ x.2 y.2 fun hxy ↦ hadj.ne (congrArg (fun z : K₁ ↦ (e z).1) (Subtype.ext hxy))
    · exact hK₂ (e x).2 (e y).2 fun hxy ↦
        hadj.ne (congrArg Subtype.val (e.injective (Subtype.ext hxy)))

lemma cliqueInduceIso_def (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    (cliqueInduceIso hK₁ hK₂ e).toEquiv = e := by rfl

@[simp, grind =]
lemma cliqueInduceIso_apply (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) (x : K₁) :
    cliqueInduceIso hK₁ hK₂ e x = e x := by rfl

@[simp, grind =]
lemma cliqueInduceIso_symm_apply (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂)
    (y : K₂) : (cliqueInduceIso hK₁ hK₂ e).symm y = e.symm y := by rfl

/-- The binary clique sum of $G_1$ and $G_2$ obtained by identifying the cliques $K_1$ and $K_2$
along $e : K_1 \simeq K_2$, constructed via `SimpleGraph.glue`. -/
def cliqueSum (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    SimpleGraph (SimpleGraph.GluingVertex (cliqueInduceIso hK₁ hK₂ e)) :=
  SimpleGraph.glue (cliqueInduceIso hK₁ hK₂ e)

lemma cliqueSum_def (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    cliqueSum hK₁ hK₂ e = SimpleGraph.glue (cliqueInduceIso hK₁ hK₂ e) := by rfl

/-- Canonical induced embedding of $G_1$ into `cliqueSum hK₁ hK₂ e`. -/
def cliqueSumInlEmb (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    G₁ ↪g cliqueSum hK₁ hK₂ e :=
  SimpleGraph.gluingInlEmb (cliqueInduceIso hK₁ hK₂ e)

/-- Canonical induced embedding of $G_2$ into `cliqueSum hK₁ hK₂ e`. -/
def cliqueSumInrEmb (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    G₂ ↪g cliqueSum hK₁ hK₂ e :=
  SimpleGraph.gluingInrEmb (cliqueInduceIso hK₁ hK₂ e)

@[simp, grind =]
lemma cliqueSumInlEmb_apply (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) (a : V₁) :
    cliqueSumInlEmb hK₁ hK₂ e a = SimpleGraph.gluingInl (cliqueInduceIso hK₁ hK₂ e) a := by rfl

@[simp, grind =]
lemma cliqueSumInrEmb_apply (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) (b : V₂) :
    cliqueSumInrEmb hK₁ hK₂ e b = SimpleGraph.gluingInr (cliqueInduceIso hK₁ hK₂ e) b := by rfl

/-- The identified image of $K_1$ inside `cliqueSum hK₁ hK₂ e` coincides with the image of $K_2$. -/
theorem image_gluingInl_eq_image_gluingInr_cliqueSum
    (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    SimpleGraph.gluingInl (cliqueInduceIso hK₁ hK₂ e) '' K₁ =
      SimpleGraph.gluingInr (cliqueInduceIso hK₁ hK₂ e) '' K₂ :=
  SimpleGraph.image_gluingInl_eq_image_gluingInr (cliqueInduceIso hK₁ hK₂ e)

/-- The identified image of $K_1$ forms a clique in `cliqueSum hK₁ hK₂ e`. -/
theorem isClique_image_gluingInl_cliqueSum
    (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    (cliqueSum hK₁ hK₂ e).IsClique
      (SimpleGraph.gluingInl (cliqueInduceIso hK₁ hK₂ e) '' K₁) := by
  rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
  rw [cliqueSum_def, SimpleGraph.glue_adj_inl_inl]
  exact hK₁ ha₁ ha₂ fun h ↦ hne (congrArg _ h)

/-- There are no edges in `cliqueSum hK₁ hK₂ e` between $V_1 \setminus K_1$ and
$V_2 \setminus K_2$. -/
theorem not_cliqueSum_adj_inl_inr (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂)
    {a : V₁} {b : V₂} (ha : a ∉ K₁) (hb : b ∉ K₂) :
    ¬ (cliqueSum hK₁ hK₂ e).Adj
      (SimpleGraph.gluingInl (cliqueInduceIso hK₁ hK₂ e) a)
      (SimpleGraph.gluingInr (cliqueInduceIso hK₁ hK₂ e) b) :=
  SimpleGraph.not_glue_adj_inl_inr (cliqueInduceIso hK₁ hK₂ e) ha hb

/-- Finite vertex-count identity for `cliqueSum`:
$|V(G_1 \cup_K G_2)| + |K_1| = |V_1| + |V_2|$. -/
theorem card_cliqueSum_vertex_add [Fintype V₁] [Fintype V₂] [Fintype K₁]
    (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂)
    [Fintype (SimpleGraph.GluingVertex (cliqueInduceIso hK₁ hK₂ e))] :
    Fintype.card (SimpleGraph.GluingVertex (cliqueInduceIso hK₁ hK₂ e)) + Fintype.card K₁ =
      Fintype.card V₁ + Fintype.card V₂ :=
  SimpleGraph.card_gluingVertex_add (cliqueInduceIso hK₁ hK₂ e)

/-- `Nat.card` vertex-count identity for `cliqueSum` without extra `Fintype` instances. -/
theorem natCard_cliqueSum_vertex_add [Finite V₁] [Finite V₂]
    (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    Nat.card (SimpleGraph.GluingVertex (cliqueInduceIso hK₁ hK₂ e)) + Nat.card K₁ =
      Nat.card V₁ + Nat.card V₂ :=
  SimpleGraph.natCard_gluingVertex_add (cliqueInduceIso hK₁ hK₂ e)

/-- **Binary Clique-Sum Clique Count Identity** (`Nat.card` form): gluing $G_1$ and $G_2$ along
cliques $K_1 \simeq K_2$ creates no new cliques and identifies the $2^{|K_1|}$ subsets of the glued
clique, so $\gamma(G_1 \cup_K G_2) + 2^{|K_1|} = \gamma(G_1) + \gamma(G_2)$. -/
theorem cliqueCount_cliqueSum_natCard [Finite V₁] [Finite V₂]
    (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    cliqueCount (cliqueSum hK₁ hK₂ e) + 2 ^ Nat.card K₁ =
      cliqueCount G₁ + cliqueCount G₂ := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  let φ := cliqueInduceIso hK₁ hK₂ e
  let _ : Fintype (SimpleGraph.GluingVertex φ) :=
    Fintype.ofEquiv _ (SimpleGraph.gluingVertexEquivSum φ).symm
  let S := Finset.univ.filter fun s : Finset (SimpleGraph.GluingVertex φ) ↦
    (cliqueSum hK₁ hK₂ e).IsClique (s : Set (SimpleGraph.GluingVertex φ))
  let S₁ := Finset.univ.filter fun s : Finset V₁ ↦ G₁.IsClique (s : Set V₁)
  let S₂ := Finset.univ.filter fun s : Finset V₂ ↦ G₂.IsClique (s : Set V₂)
  let A := S₁.image fun s ↦ s.image (SimpleGraph.gluingInl φ)
  let B := S₂.image fun s ↦ s.image (SimpleGraph.gluingInr φ)
  let Kfin : Finset (SimpleGraph.GluingVertex φ) :=
    K₁.toFinset.image (SimpleGraph.gluingInl φ)
  have hA : #A = #S₁ := Finset.card_image_of_injective _
    (Finset.image_injective (SimpleGraph.gluingInl_injective φ))
  have hB : #B = #S₂ := Finset.card_image_of_injective _
    (Finset.image_injective (SimpleGraph.gluingInr_injective φ))
  have hunion : A ∪ B = S := by
    ext s
    simp only [A, B, S, S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩)
      · rw [Finset.coe_image]
        rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
        exact (SimpleGraph.glue_adj_inl_inl φ a₁ a₂).mpr
          (hs₁ ha₁ ha₂ fun h ↦ hne (congrArg _ h))
      · rw [Finset.coe_image]
        rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne
        exact (SimpleGraph.glue_adj_inr_inr φ b₁ b₂).mpr
          (hs₂ hb₁ hb₂ fun h ↦ hne (congrArg _ h))
    · by_cases hsubL : (s : Set (SimpleGraph.GluingVertex φ)) ⊆
          Set.range (SimpleGraph.gluingInl φ)
      · refine Or.inl ⟨Finset.univ.filter fun a : V₁ ↦ SimpleGraph.gluingInl φ a ∈ s, ?_,
          image_filter_mem_eq_of_subset_range hsubL⟩
        rintro a₁ ha₁ a₂ ha₂ hne
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha₁ ha₂
        exact (SimpleGraph.glue_adj_inl_inl φ a₁ a₂).mp
          (hs (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂)
            ((SimpleGraph.gluingInl_injective φ).ne hne))
      · have hsubR : (s : Set (SimpleGraph.GluingVertex φ)) ⊆
            Set.range (SimpleGraph.gluingInr φ) := by
          obtain ⟨u, hu, hunotL⟩ := Set.not_subset.mp hsubL
          rcases SimpleGraph.gluingVertex_eq_inl_or_inr φ u with ⟨a, rfl⟩ | ⟨b₀, rfl⟩
          · exact False.elim (hunotL ⟨a, rfl⟩)
          · have hb₀ : b₀ ∉ K₂ := fun hb₀K ↦ hunotL <| by
              have hmem : SimpleGraph.gluingInr φ b₀ ∈ SimpleGraph.gluingInr φ '' K₂ :=
                ⟨b₀, hb₀K, rfl⟩
              rw [← SimpleGraph.image_gluingInl_eq_image_gluingInr φ] at hmem
              obtain ⟨a, _, ha⟩ := hmem
              exact ⟨a, ha⟩
            intro v hv
            rcases SimpleGraph.gluingVertex_eq_inl_or_inr φ v with ⟨a, rfl⟩ | ⟨b, rfl⟩
            · by_cases haK : a ∈ K₁
              · have hmem : SimpleGraph.gluingInl φ a ∈ SimpleGraph.gluingInl φ '' K₁ :=
                  ⟨a, haK, rfl⟩
                rw [SimpleGraph.image_gluingInl_eq_image_gluingInr φ] at hmem
                obtain ⟨b, _, hb⟩ := hmem
                exact ⟨b, hb⟩
              · have hne : SimpleGraph.gluingInl φ a ≠ SimpleGraph.gluingInr φ b₀ := fun hEq ↦
                  hunotL ⟨a, hEq⟩
                exact False.elim (SimpleGraph.not_glue_adj_inl_inr φ haK hb₀
                  (hs hv hu hne))
            · exact ⟨b, rfl⟩
        refine Or.inr ⟨Finset.univ.filter fun b : V₂ ↦ SimpleGraph.gluingInr φ b ∈ s, ?_,
          image_filter_mem_eq_of_subset_range hsubR⟩
        rintro b₁ hb₁ b₂ hb₂ hne
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb₁ hb₂
        exact (SimpleGraph.glue_adj_inr_inr φ b₁ b₂).mp
          (hs (Finset.mem_coe.mpr hb₁) (Finset.mem_coe.mpr hb₂)
            ((SimpleGraph.gluingInr_injective φ).ne hne))
  have hinter : A ∩ B = Kfin.powerset := by
    ext s
    simp only [A, B, S₁, S₂, Kfin, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_powerset]
    refine ⟨?_, fun hsub ↦ ?_⟩
    · rintro ⟨⟨s₁, _, rfl⟩, ⟨s₂, _, heq⟩⟩ u hu
      have huR : u ∈ s₂.image (SimpleGraph.gluingInr φ) := heq ▸ hu
      rw [Finset.mem_image] at hu huR ⊢
      obtain ⟨a, _, rfl⟩ := hu
      obtain ⟨b, _, hb⟩ := huR
      obtain ⟨haK, _, _⟩ := (SimpleGraph.gluingInr_eq_gluingInl_iff φ).mp hb
      exact ⟨a, Set.mem_toFinset.mpr haK, rfl⟩
    · have hcoe : (s : Set (SimpleGraph.GluingVertex φ)) ⊆ SimpleGraph.gluingInl φ '' K₁ := by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hsub hu)
        exact ⟨a, Set.mem_toFinset.mp ha, rfl⟩
      have hcoeR : (s : Set (SimpleGraph.GluingVertex φ)) ⊆ SimpleGraph.gluingInr φ '' K₂ := by
        rwa [← SimpleGraph.image_gluingInl_eq_image_gluingInr φ]
      refine ⟨⟨Finset.univ.filter fun a : V₁ ↦ SimpleGraph.gluingInl φ a ∈ s, ?_,
          image_filter_mem_eq_of_subset_range (hcoe.trans (Set.image_subset_range _ _))⟩,
        ⟨Finset.univ.filter fun b : V₂ ↦ SimpleGraph.gluingInr φ b ∈ s, ?_,
          image_filter_mem_eq_of_subset_range (hcoeR.trans (Set.image_subset_range _ _))⟩⟩
      · apply hK₁.subset
        intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
        obtain ⟨a', ha'K, hEq⟩ := hcoe (Finset.mem_coe.mpr ha)
        rwa [← SimpleGraph.gluingInl_injective φ hEq]
      · apply hK₂.subset
        intro b hb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
        obtain ⟨b', hb'K, hEq⟩ := hcoeR (Finset.mem_coe.mpr hb)
        rwa [← SimpleGraph.gluingInr_injective φ hEq]
  have hKcard : #Kfin = Nat.card K₁ := by
    rw [Finset.card_image_of_injective _ (SimpleGraph.gluingInl_injective φ), Set.toFinset_card,
      Nat.card_eq_fintype_card]
  rw [cliqueCount_eq_card_filter, cliqueCount_eq_card_filter, cliqueCount_eq_card_filter]
  change #S + 2 ^ Nat.card K₁ = #S₁ + #S₂
  have hcard := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, Finset.card_powerset, hKcard, hA, hB] at hcard
  exact hcard

/-- **Binary Clique-Sum Clique Count Identity** (`Fintype.card` form):
$\gamma(G_1 \cup_K G_2) + 2^{|K_1|} = \gamma(G_1) + \gamma(G_2)$. -/
theorem cliqueCount_cliqueSum [Finite V₁] [Finite V₂] [Fintype K₁]
    (hK₁ : G₁.IsClique K₁) (hK₂ : G₂.IsClique K₂) (e : K₁ ≃ K₂) :
    cliqueCount (cliqueSum hK₁ hK₂ e) + 2 ^ Fintype.card K₁ =
      cliqueCount G₁ + cliqueCount G₂ := by
  rw [← Nat.card_eq_fintype_card]
  exact cliqueCount_cliqueSum_natCard hK₁ hK₂ e

end BinaryCliqueSum

/-! ### 5. Iterated ($w$-Fold) Clique Sums Along a Common $m$-Clique -/

section FamilyCliqueSum

/-- Vertex type of the $w$-fold clique sum of graphs $H_i$ along designated $m$-cliques
$M_0^i \subseteq V_i$: a common core `Fin m` together with the disjoint union of the complement
vertex sets $V_i \setminus M_0^i$. -/
abbrev FamilyCliqueSumVertex {w : ℕ} (m : ℕ) {V : Fin w → Type*} (M₀ : ∀ i, Set (V i)) : Type _ :=
  Fin m ⊕ (Σ i : Fin w, {v : V i // v ∉ M₀ i})

/-- A bijection `e : Fin m ≃ K` onto a clique `K` of `G` defines a graph isomorphism from the
complete graph on `Fin m` to the induced subgraph `G.induce K`. -/
def topIsoInduceClique {V : Type*} {G : SimpleGraph V} {K : Set V} {m : ℕ}
    (hK : G.IsClique K) (e : Fin m ≃ K) :
    (⊤ : SimpleGraph (Fin m)) ≃g G.induce K where
  toEquiv := e
  map_rel_iff' := fun {a b} ↦ by
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.top_adj]
    exact ⟨fun hadj hEq ↦ hadj.ne (congrArg (fun z ↦ (e z).1) hEq),
      fun hne ↦ hK (e a).2 (e b).2 fun hEq ↦ hne (e.injective (Subtype.ext hEq))⟩

@[simp, grind =]
lemma topIsoInduceClique_apply {V : Type*} {G : SimpleGraph V} {K : Set V} {m : ℕ}
    (hK : G.IsClique K) (e : Fin m ≃ K) (a : Fin m) :
    topIsoInduceClique hK e a = e a := by rfl

/-- Gluing a finite family of simple graphs $H_i$ along graph isomorphisms
$\varphi_i : \top_{\mathrm{Fin}\, m} \simeq_{\mathrm{g}} H_i[M_0^i]$. -/
def glueFamilyAlongTop {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (φ : ∀ i, (⊤ : SimpleGraph (Fin m)) ≃g (H i).induce (M₀ i)) :
    SimpleGraph (FamilyCliqueSumVertex m M₀) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr ⟨i, x⟩ => (H i).Adj (φ i a).1 x.1
    | .inr ⟨i, x⟩, .inl a => (H i).Adj x.1 (φ i a).1
    | .inr ⟨i, x⟩, .inr ⟨j, y⟩ => ∃ h : i = j, (H i).Adj x.1 (h ▸ y).1
  symm := ⟨by
    rintro (a | ⟨i, x⟩) (b | ⟨j, y⟩) hadj
    · exact hadj.symm
    · exact hadj.symm
    · exact hadj.symm
    · rcases hadj with ⟨rfl, hadj⟩
      exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨i, x⟩) hadj
    · exact hadj rfl
    · rcases hadj with ⟨h, hadj⟩
      cases h
      exact (H i).ne_of_adj hadj rfl⟩

/-- The $w$-fold clique sum of a finite family of graphs $H_i$ along $m$-cliques $M_0^i$ identified
with `Fin m` via `e i : Fin m ≃ M₀ i`. -/
def familyCliqueSum {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) :
    SimpleGraph (FamilyCliqueSumVertex m M₀) :=
  glueFamilyAlongTop fun i ↦ topIsoInduceClique (hM₀ i) (e i)

lemma familyCliqueSum_def {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) :
    familyCliqueSum hM₀ e = glueFamilyAlongTop fun i ↦ topIsoInduceClique (hM₀ i) (e i) := by rfl

@[simp, grind =]
theorem familyCliqueSum_adj_inl_inl {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i)
    (a b : Fin m) :
    (familyCliqueSum hM₀ e).Adj (.inl a) (.inl b) ↔ a ≠ b := by rfl

@[simp, grind =]
theorem familyCliqueSum_adj_inl_inr {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i)
    (a : Fin m) (i : Fin w) (x : {v : V i // v ∉ M₀ i}) :
    (familyCliqueSum hM₀ e).Adj (.inl a) (.inr ⟨i, x⟩) ↔ (H i).Adj (e i a).1 x.1 := by rfl

@[simp, grind =]
theorem familyCliqueSum_adj_inr_inl {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i)
    (i : Fin w) (x : {v : V i // v ∉ M₀ i}) (a : Fin m) :
    (familyCliqueSum hM₀ e).Adj (.inr ⟨i, x⟩) (.inl a) ↔ (H i).Adj x.1 (e i a).1 := by rfl

@[simp, grind =]
theorem familyCliqueSum_adj_inr_same {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i)
    (i : Fin w) (x y : {v : V i // v ∉ M₀ i}) :
    (familyCliqueSum hM₀ e).Adj (.inr ⟨i, x⟩) (.inr ⟨i, y⟩) ↔ (H i).Adj x.1 y.1 :=
  ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

/-- Distinct summands $i \neq j$ have no edges between their complement parts
$V_i \setminus M_0^i$ and $V_j \setminus M_0^j$ in `familyCliqueSum`. -/
theorem not_familyCliqueSum_adj_inr_of_ne {w m : ℕ} {V : Fin w → Type*}
    {H : ∀ i, SimpleGraph (V i)} {M₀ : ∀ i, Set (V i)}
    (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i)
    {i j : Fin w} (hij : i ≠ j) (x : {v : V i // v ∉ M₀ i}) (y : {v : V j // v ∉ M₀ j}) :
    ¬ (familyCliqueSum hM₀ e).Adj (.inr ⟨i, x⟩) (.inr ⟨j, y⟩) :=
  fun ⟨h, _⟩ ↦ hij h

/-- The common core `Set.range Sum.inl` forms an $m$-clique in `familyCliqueSum hM₀ e`. -/
theorem isClique_range_inl_familyCliqueSum {w m : ℕ} {V : Fin w → Type*}
    {H : ∀ i, SimpleGraph (V i)} {M₀ : ∀ i, Set (V i)}
    (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) :
    (familyCliqueSum hM₀ e).IsClique (Set.range Sum.inl) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  exact fun hab ↦ hne (congrArg Sum.inl hab)

/-- Canonical induced graph embedding of the $i$-th summand $H_i$ into `familyCliqueSum hM₀ e`,
mapping $M_0^i$ onto `Set.range Sum.inl` and $V_i \setminus M_0^i$ onto the $i$-th fiber. -/
noncomputable def familyInEmb {w m : ℕ} {V : Fin w → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) (i : Fin w) :
    H i ↪g familyCliqueSum hM₀ e := by
  classical
  let f : V i → FamilyCliqueSumVertex m M₀ := fun v ↦
    if hv : v ∈ M₀ i then .inl ((e i).symm ⟨v, hv⟩) else .inr ⟨i, ⟨v, hv⟩⟩
  have hinj : Function.Injective f := fun u v hEq ↦ by
    dsimp only [f] at hEq
    by_cases hu : u ∈ M₀ i <;> by_cases hv : v ∈ M₀ i <;> simp only [hu, hv, ↓reduceDIte] at hEq
    · exact congrArg Subtype.val ((e i).symm.injective (Sum.inl.inj hEq))
    · exact False.elim (Sum.inl_ne_inr hEq)
    · exact False.elim (Sum.inl_ne_inr hEq.symm)
    · exact congrArg Subtype.val (heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inr.inj hEq)).2)
  refine { toEmbedding := ⟨f, hinj⟩, map_rel_iff' := fun {u v} ↦ ?_ }
  simp only [Function.Embedding.coeFn_mk, f]
  by_cases hu : u ∈ M₀ i <;> by_cases hv : v ∈ M₀ i <;> simp only [hu, hv, ↓reduceDIte]
  · rw [familyCliqueSum_adj_inl_inl]
    exact ⟨fun hne ↦ hM₀ i hu hv fun hEq ↦ hne (congrArg (fun z ↦ (e i).symm z) (Subtype.ext hEq)),
      fun hadj hEq ↦ hadj.ne (congrArg Subtype.val ((e i).symm.injective hEq))⟩
  · rw [familyCliqueSum_adj_inl_inr,
      show (e i ((e i).symm ⟨u, hu⟩)).1 = u from
        congrArg Subtype.val ((e i).apply_symm_apply ⟨u, hu⟩)]
  · rw [familyCliqueSum_adj_inr_inl,
      show (e i ((e i).symm ⟨v, hv⟩)).1 = v from
        congrArg Subtype.val ((e i).apply_symm_apply ⟨v, hv⟩)]
  · rw [familyCliqueSum_adj_inr_same]

/-- For $w = 1$, `familyCliqueSum hM₀ e` is canonically isomorphic to $H_0$. -/
noncomputable def familyCliqueSumIsoOne {m : ℕ} {V : Fin 1 → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) :
    familyCliqueSum hM₀ e ≃g H 0 := by
  classical
  let eqv : FamilyCliqueSumVertex m M₀ ≃ V 0 :=
    { toFun := fun
        | .inl a => (e 0 a).1
        | .inr ⟨i, x⟩ => (Subsingleton.elim i 0 ▸ x).1
      invFun := fun v ↦ if hv : v ∈ M₀ 0 then .inl ((e 0).symm ⟨v, hv⟩) else .inr ⟨0, ⟨v, hv⟩⟩
      left_inv := by
        rintro (a | ⟨i, x⟩)
        · simp [(e 0 a).2]
        · obtain rfl := Subsingleton.elim i 0; simp [x.2]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ M₀ 0
        · simp only [hv, ↓reduceDIte]
          exact congrArg Subtype.val ((e 0).apply_symm_apply ⟨v, hv⟩)
        · simp [hv] }
  refine { toEquiv := eqv, map_rel_iff' := fun {u v} ↦ ?_ }
  rcases u with a | ⟨i, x⟩ <;> rcases v with b | ⟨j, y⟩
  · simp only [eqv, Equiv.coe_fn_mk, familyCliqueSum_adj_inl_inl]
    exact ⟨fun hadj hab ↦ hadj.ne (congrArg (fun c ↦ (e 0 c).1) hab),
      fun hab ↦ hM₀ 0 (e 0 a).2 (e 0 b).2 fun hEq ↦ hab ((e 0).injective (Subtype.ext hEq))⟩
  · obtain rfl := Subsingleton.elim j 0; rfl
  · obtain rfl := Subsingleton.elim i 0; rfl
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; simp [eqv]

/-- Canonical equivalence between the core clique `Set.range Sum.inl` of `familyCliqueSum` and a
clique $K$ parametrized by `eK : Fin m ≃ K`. -/
noncomputable def rangeInlEquivClique {w m : ℕ} {V : Fin w → Type*} (M₀ : ∀ i, Set (V i))
    {W : Type*} {K : Set W} (eK : Fin m ≃ K) :
    (Set.range Sum.inl : Set (FamilyCliqueSumVertex m M₀)) ≃ K :=
  (Equiv.ofInjective (Sum.inl : Fin m → FamilyCliqueSumVertex m M₀) Sum.inl_injective).symm.trans eK

@[simp, grind =]
lemma rangeInlEquivClique_inl {w m : ℕ} {V : Fin w → Type*} (M₀ : ∀ i, Set (V i))
    {W : Type*} {K : Set W} (eK : Fin m ≃ K) (a : Fin m)
    (ha : (Sum.inl a : FamilyCliqueSumVertex m M₀) ∈ Set.range Sum.inl) :
    rangeInlEquivClique M₀ eK ⟨Sum.inl a, ha⟩ = eK a := by
  simp [rangeInlEquivClique]

/-- **Inductive Decomposition of `familyCliqueSum`**: the $(w + 1)$-fold clique sum is canonically
graph-isomorphic to the binary `cliqueSum` of the $w$-prefix `familyCliqueSum` with the last graph
$H_{\mathrm{last}}$ along `Fin m`. -/
noncomputable def familyCliqueSumIsoSucc {w m : ℕ} {V : Fin (w + 1) → Type*}
    {H : ∀ i, SimpleGraph (V i)} {M₀ : ∀ i, Set (V i)}
    (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) :
    familyCliqueSum hM₀ e ≃g
      cliqueSum
        (isClique_range_inl_familyCliqueSum (fun i : Fin w ↦ hM₀ i.castSucc)
          (fun i : Fin w ↦ e i.castSucc))
        (hM₀ (Fin.last w))
        (rangeInlEquivClique (fun i : Fin w ↦ M₀ i.castSucc) (e (Fin.last w))) := by
  let M₀' : ∀ i : Fin w, Set (V i.castSucc) := fun i ↦ M₀ i.castSucc
  let hM₀' : ∀ i : Fin w, (H i.castSucc).IsClique (M₀' i) := fun i ↦ hM₀ i.castSucc
  let e' : ∀ i : Fin w, Fin m ≃ M₀' i := fun i ↦ e i.castSucc
  let hK_pref := isClique_range_inl_familyCliqueSum hM₀' e'
  let e_pref := rangeInlEquivClique M₀' (e (Fin.last w))
  let φ := cliqueInduceIso hK_pref (hM₀ (Fin.last w)) e_pref
  let psi : FamilyCliqueSumVertex m M₀ ≃
      FamilyCliqueSumVertex m M₀' ⊕ {v : V (Fin.last w) // v ∉ M₀ (Fin.last w)} :=
    { toFun := fun u ↦ match u with
        | .inl a => .inl (.inl a)
        | .inr ⟨i, x⟩ =>
            Fin.lastCases (motive := fun i ↦ {v : V i // v ∉ M₀ i} →
                FamilyCliqueSumVertex m M₀' ⊕ {v : V (Fin.last w) // v ∉ M₀ (Fin.last w)})
              (fun y ↦ .inr y)
              (fun j z ↦ .inl (.inr ⟨j, z⟩))
              i x
      invFun := fun
        | .inl (.inl a) => .inl a
        | .inl (.inr ⟨j, z⟩) => .inr ⟨j.castSucc, z⟩
        | .inr y => .inr ⟨Fin.last w, y⟩
      left_inv := by
        rintro (a | ⟨i, x⟩)
        · rfl
        · refine i.lastCases ?_ (fun j ↦ ?_) x
          · intro y; simp
          · intro z; simp
      right_inv := by
        rintro ((a | ⟨j, z⟩) | y) <;> simp }
  let eqv := psi.trans (SimpleGraph.gluingVertexEquivSum φ).symm
  have heqv_inl : ∀ a : Fin m, eqv (.inl a) = SimpleGraph.gluingInl φ (.inl a) := fun _ ↦ rfl
  have heqv_last : ∀ y : {v : V (Fin.last w) // v ∉ M₀ (Fin.last w)},
      eqv (.inr ⟨Fin.last w, y⟩) = SimpleGraph.gluingInr φ y.1 := fun y ↦ by
    have hpsi : psi (.inr ⟨Fin.last w, y⟩) = .inr y := by simp [psi]
    exact (congrArg (SimpleGraph.gluingVertexEquivSum φ).symm hpsi).trans
      (SimpleGraph.gluingVertexEquivSum_symm_inr φ y)
  have heqv_cast : ∀ (j : Fin w) (z : {v : V j.castSucc // v ∉ M₀ j.castSucc}),
      eqv (.inr ⟨j.castSucc, z⟩) = SimpleGraph.gluingInl φ (.inr ⟨j, z⟩) := fun j z ↦ by
    have hpsi : psi (.inr ⟨j.castSucc, z⟩) = .inl (.inr ⟨j, z⟩) := by simp [psi]
    exact (congrArg (SimpleGraph.gluingVertexEquivSum φ).symm hpsi).trans
      (SimpleGraph.gluingVertexEquivSum_symm_inl φ (.inr ⟨j, z⟩))
  have hgl_inl : ∀ a : Fin m,
      SimpleGraph.gluingInl φ (Sum.inl a) =
        SimpleGraph.gluingInr φ (e (Fin.last w) a).1 := by
    intro a
    have h := SimpleGraph.gluingInl_apply_eq_gluingInr φ ⟨Sum.inl a, ⟨a, rfl⟩⟩
    have hφ : φ ⟨Sum.inl a, ⟨a, rfl⟩⟩ = e (Fin.last w) a :=
      rangeInlEquivClique_inl M₀' (e (Fin.last w)) a ⟨a, rfl⟩
    rwa [hφ] at h
  refine { toEquiv := eqv, map_rel_iff' := fun {u v} ↦ ?_ }
  change (cliqueSum hK_pref (hM₀ (Fin.last w)) e_pref).Adj (eqv u) (eqv v) ↔
    (familyCliqueSum hM₀ e).Adj u v
  rcases u with a | ⟨i, x⟩ <;> rcases v with b | ⟨j, y⟩
  · rw [heqv_inl, heqv_inl, cliqueSum_def, SimpleGraph.glue_adj_inl_inl]; rfl
  · refine j.lastCases (fun y' ↦ ?_) (fun j' y' ↦ ?_) y
    · rw [heqv_inl, heqv_last, hgl_inl, cliqueSum_def, SimpleGraph.glue_adj_inr_inr,
        familyCliqueSum_adj_inl_inr]
    · rw [heqv_inl, heqv_cast, cliqueSum_def, SimpleGraph.glue_adj_inl_inl]; rfl
  · refine i.lastCases (fun x' ↦ ?_) (fun i' x' ↦ ?_) x
    · rw [heqv_last, heqv_inl, hgl_inl, cliqueSum_def, SimpleGraph.glue_adj_inr_inr,
        familyCliqueSum_adj_inr_inl]
    · rw [heqv_cast, heqv_inl, cliqueSum_def, SimpleGraph.glue_adj_inl_inl]; rfl
  · refine i.lastCases (fun x' ↦ ?_) (fun i' x' ↦ ?_) x
    · refine j.lastCases (fun y' ↦ ?_) (fun j' y' ↦ ?_) y
      · rw [heqv_last, heqv_last, cliqueSum_def, SimpleGraph.glue_adj_inr_inr,
          familyCliqueSum_adj_inr_same]
      · rw [heqv_last, heqv_cast, cliqueSum_def]
        exact iff_of_false
          (fun hadj ↦ SimpleGraph.not_glue_adj_inl_inr φ
            (a := (.inr ⟨j', y'⟩ : FamilyCliqueSumVertex m M₀')) (by simp) x'.2 hadj.symm)
          (not_familyCliqueSum_adj_inr_of_ne hM₀ e (Fin.castSucc_ne_last j').symm x' y')
    · refine j.lastCases (fun y' ↦ ?_) (fun j' y' ↦ ?_) y
      · rw [heqv_cast, heqv_last, cliqueSum_def]
        exact iff_of_false
          (SimpleGraph.not_glue_adj_inl_inr φ
            (a := (.inr ⟨i', x'⟩ : FamilyCliqueSumVertex m M₀')) (by simp) y'.2)
          (not_familyCliqueSum_adj_inr_of_ne hM₀ e (Fin.castSucc_ne_last i') x' y')
      · rw [heqv_cast, heqv_cast, cliqueSum_def, SimpleGraph.glue_adj_inl_inl]
        by_cases hij : i' = j'
        · subst hij; rw [familyCliqueSum_adj_inr_same, familyCliqueSum_adj_inr_same]
        · exact iff_of_false
            (not_familyCliqueSum_adj_inr_of_ne hM₀' e' hij x' y')
            (not_familyCliqueSum_adj_inr_of_ne hM₀ e (Fin.castSucc_inj.not.mpr hij) x' y')

/-- For $w = 2$, `familyCliqueSum hM₀ e` is graph-isomorphic to the binary `cliqueSum` of $H_0$
and $H_1$ along `(e 0).symm.trans (e 1)`. -/
noncomputable def familyCliqueSumIsoTwo {m : ℕ} {V : Fin 2 → Type*} {H : ∀ i, SimpleGraph (V i)}
    {M₀ : ∀ i, Set (V i)} (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) :
    familyCliqueSum hM₀ e ≃g cliqueSum (hM₀ 0) (hM₀ 1) ((e 0).symm.trans (e 1)) := by
  classical
  let φ := cliqueInduceIso (hM₀ 0) (hM₀ 1) ((e 0).symm.trans (e 1))
  let psi : FamilyCliqueSumVertex m M₀ ≃ V 0 ⊕ {v : V 1 // v ∉ M₀ 1} :=
    { toFun := fun
        | .inl a => .inl (e 0 a).1
        | .inr ⟨⟨0, _⟩, z⟩ => .inl z.1
        | .inr ⟨⟨1, _⟩, y⟩ => .inr y
      invFun := fun
        | .inl v => if hv : v ∈ M₀ 0 then .inl ((e 0).symm ⟨v, hv⟩) else .inr ⟨0, ⟨v, hv⟩⟩
        | .inr y => .inr ⟨1, y⟩
      left_inv := by
        rintro (a | ⟨⟨_ | _ | _, hi⟩, x⟩)
        · simp [(e 0 a).2]
        · have hx0 : x.1 ∉ M₀ 0 := x.2
          change (if hv : x.1 ∈ M₀ 0 then Sum.inl ((e 0).symm ⟨x.1, hv⟩)
            else Sum.inr (⟨0, ⟨x.1, hv⟩⟩ : Σ k : Fin 2, {v : V k // v ∉ M₀ k})) = Sum.inr ⟨0, x⟩
          simp [hx0]
        · rfl
        · omega
      right_inv := by
        rintro (v | y)
        · by_cases hv : v ∈ M₀ 0
          · simp only [hv, ↓reduceDIte]
            exact congrArg Sum.inl (congrArg Subtype.val ((e 0).apply_symm_apply ⟨v, hv⟩))
          · simp [hv]
        · rfl }
  let eqv := psi.trans (SimpleGraph.gluingVertexEquivSum φ).symm
  have hgl_inl : ∀ a : Fin m,
      SimpleGraph.gluingInl φ (e 0 a).1 = SimpleGraph.gluingInr φ (e 1 a).1 := fun a ↦ by
    have h := SimpleGraph.gluingInl_apply_eq_gluingInr φ (e 0 a)
    have hφ : φ (e 0 a) = e 1 a := by simp [φ]
    rwa [hφ] at h
  refine { toEquiv := eqv, map_rel_iff' := fun {u v} ↦ ?_ }
  change (cliqueSum (hM₀ 0) (hM₀ 1) ((e 0).symm.trans (e 1))).Adj (eqv u) (eqv v) ↔
    (familyCliqueSum hM₀ e).Adj u v
  rcases u with a | ⟨⟨_ | _ | _, hi⟩, x⟩ <;> try omega
  · rcases v with b | ⟨⟨_ | _ | _, hj⟩, y⟩ <;> try omega
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInl φ (e 0 a).1)
        (SimpleGraph.gluingInl φ (e 0 b).1) ↔ _
      rw [cliqueSum_def, SimpleGraph.glue_adj_inl_inl, familyCliqueSum_adj_inl_inl]
      exact ⟨fun hadj hab ↦ hadj.ne (congrArg (fun c ↦ (e 0 c).1) hab),
        fun hab ↦ hM₀ 0 (e 0 a).2 (e 0 b).2 fun hEq ↦ hab ((e 0).injective (Subtype.ext hEq))⟩
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInl φ (e 0 a).1)
        (SimpleGraph.gluingInl φ y.1) ↔ (familyCliqueSum hM₀ e).Adj (.inl a) (.inr ⟨0, y⟩)
      rw [cliqueSum_def, SimpleGraph.glue_adj_inl_inl, familyCliqueSum_adj_inl_inr]
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInl φ (e 0 a).1)
        (SimpleGraph.gluingInr φ y.1) ↔ (familyCliqueSum hM₀ e).Adj (.inl a) (.inr ⟨1, y⟩)
      rw [hgl_inl, cliqueSum_def, SimpleGraph.glue_adj_inr_inr, familyCliqueSum_adj_inl_inr]
  · rcases v with b | ⟨⟨_ | _ | _, hj⟩, y⟩ <;> try omega
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInl φ x.1)
        (SimpleGraph.gluingInl φ (e 0 b).1) ↔ (familyCliqueSum hM₀ e).Adj (.inr ⟨0, x⟩) (.inl b)
      rw [cliqueSum_def, SimpleGraph.glue_adj_inl_inl, familyCliqueSum_adj_inr_inl]
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInl φ x.1)
        (SimpleGraph.gluingInl φ y.1) ↔ (familyCliqueSum hM₀ e).Adj (.inr ⟨0, x⟩) (.inr ⟨0, y⟩)
      rw [cliqueSum_def, SimpleGraph.glue_adj_inl_inl, familyCliqueSum_adj_inr_same]
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInl φ x.1)
        (SimpleGraph.gluingInr φ y.1) ↔ (familyCliqueSum hM₀ e).Adj (.inr ⟨0, x⟩) (.inr ⟨1, y⟩)
      rw [cliqueSum_def]
      exact iff_of_false (SimpleGraph.not_glue_adj_inl_inr φ x.2 y.2)
        (not_familyCliqueSum_adj_inr_of_ne hM₀ e (i := 0) (j := 1) (by decide) x y)
  · rcases v with b | ⟨⟨_ | _ | _, hj⟩, y⟩ <;> try omega
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInr φ x.1)
        (SimpleGraph.gluingInl φ (e 0 b).1) ↔ (familyCliqueSum hM₀ e).Adj (.inr ⟨1, x⟩) (.inl b)
      rw [hgl_inl, cliqueSum_def, SimpleGraph.glue_adj_inr_inr, familyCliqueSum_adj_inr_inl]
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInr φ x.1)
        (SimpleGraph.gluingInl φ y.1) ↔ (familyCliqueSum hM₀ e).Adj (.inr ⟨1, x⟩) (.inr ⟨0, y⟩)
      rw [cliqueSum_def]
      exact iff_of_false (fun hadj ↦ SimpleGraph.not_glue_adj_inl_inr φ y.2 x.2 hadj.symm)
        (not_familyCliqueSum_adj_inr_of_ne hM₀ e (i := 1) (j := 0) (by decide) x y)
    · change (cliqueSum _ _ _).Adj (SimpleGraph.gluingInr φ x.1)
        (SimpleGraph.gluingInr φ y.1) ↔ (familyCliqueSum hM₀ e).Adj (.inr ⟨1, x⟩) (.inr ⟨1, y⟩)
      rw [cliqueSum_def, SimpleGraph.glue_adj_inr_inr, familyCliqueSum_adj_inr_same]

/-- `Nat.card` vertex count of `FamilyCliqueSumVertex m M₀`:
$|V(H)| = m + \sum_{i=1}^w (|V_i| - m)$. -/
theorem natCard_familyCliqueSumVertex {w m : ℕ} {V : Fin w → Type*} [∀ i, Fintype (V i)]
    {M₀ : ∀ i, Set (V i)} (e : ∀ i, Fin m ≃ M₀ i) :
    Nat.card (FamilyCliqueSumVertex m M₀) = m + ∑ i : Fin w, (Fintype.card (V i) - m) := by
  classical
  have hcompl : ∀ i : Fin w, Nat.card {v : V i // v ∉ M₀ i} = Fintype.card (V i) - m := by
    intro i
    have hsum : Fintype.card (M₀ i) + Fintype.card {v : V i // v ∉ M₀ i} = Fintype.card (V i) := by
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· ∈ M₀ i))]
    have hM : Fintype.card (M₀ i) = m := by
      rw [← Fintype.card_fin m]
      exact Fintype.card_congr (e i).symm
    rw [Nat.card_eq_fintype_card]
    omega
  rw [FamilyCliqueSumVertex, Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, hcompl i]

/-- `Fintype.card` vertex count of `FamilyCliqueSumVertex m M₀`. -/
theorem card_familyCliqueSumVertex {w m : ℕ} {V : Fin w → Type*} [∀ i, Fintype (V i)]
    {M₀ : ∀ i, Set (V i)} (e : ∀ i, Fin m ≃ M₀ i)
    [Fintype (FamilyCliqueSumVertex m M₀)] :
    Fintype.card (FamilyCliqueSumVertex m M₀) = m + ∑ i : Fin w, (Fintype.card (V i) - m) := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_familyCliqueSumVertex e

/-- When each summand $H_i$ has $m + k_i$ vertices, the $w$-fold clique sum has
$m + \sum_{i=1}^w k_i$ vertices. -/
theorem natCard_familyCliqueSumVertex_eq_add_sum {w m : ℕ} {V : Fin w → Type*}
    [∀ i, Fintype (V i)] {M₀ : ∀ i, Set (V i)} (e : ∀ i, Fin m ≃ M₀ i)
    {k : Fin w → ℕ} (hV : ∀ i, Fintype.card (V i) = m + k i) :
    Nat.card (FamilyCliqueSumVertex m M₀) = m + ∑ i : Fin w, k i := by
  rw [natCard_familyCliqueSumVertex e]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hV i, Nat.add_sub_cancel_left]

/-- `Fintype.card` companion to `natCard_familyCliqueSumVertex_eq_add_sum`. -/
theorem card_familyCliqueSumVertex_eq_add_sum {w m : ℕ} {V : Fin w → Type*}
    [∀ i, Fintype (V i)] {M₀ : ∀ i, Set (V i)} (e : ∀ i, Fin m ≃ M₀ i)
    [Fintype (FamilyCliqueSumVertex m M₀)]
    {k : Fin w → ℕ} (hV : ∀ i, Fintype.card (V i) = m + k i) :
    Fintype.card (FamilyCliqueSumVertex m M₀) = m + ∑ i : Fin w, k i := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_familyCliqueSumVertex_eq_add_sum e hV

/-- **$w$-Fold Clique-Sum Clique Count Identity**: for $w \ge 1$ finite graphs $H_i$ glued along
common $m$-cliques $M_0^i$, no new cliques are created and the $2^m$ subsets of the core clique are
overcounted $w - 1$ times:
$\gamma(\mathrm{familyCliqueSum}) + (w - 1) 2^m = \sum_{i=1}^w \gamma(H_i)$. -/
theorem cliqueCount_familyCliqueSum {w m : ℕ} (hw : 0 < w) {V : Fin w → Type*}
    [∀ i, Finite (V i)] {H : ∀ i, SimpleGraph (V i)} {M₀ : ∀ i, Set (V i)}
    (hM₀ : ∀ i, (H i).IsClique (M₀ i)) (e : ∀ i, Fin m ≃ M₀ i) :
    cliqueCount (familyCliqueSum hM₀ e) + (w - 1) * 2 ^ m =
      ∑ i : Fin w, cliqueCount (H i) := by
  induction w with
  | zero => omega
  | succ w ih =>
    rcases Nat.eq_zero_or_pos w with rfl | hw'
    · rw [cliqueCount_congr (familyCliqueSumIsoOne hM₀ e)]
      simp
    · classical
      let _ : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
      let M₀' : ∀ i : Fin w, Set (V i.castSucc) := fun i ↦ M₀ i.castSucc
      let hM₀' : ∀ i : Fin w, (H i.castSucc).IsClique (M₀' i) := fun i ↦ hM₀ i.castSucc
      let e' : ∀ i : Fin w, Fin m ≃ M₀' i := fun i ↦ e i.castSucc
      have hcongr := cliqueCount_congr (familyCliqueSumIsoSucc hM₀ e)
      have hcardK : Nat.card (Set.range Sum.inl : Set (FamilyCliqueSumVertex m M₀')) = m :=
        calc
          Nat.card (Set.range Sum.inl : Set (FamilyCliqueSumVertex m M₀'))
            = Nat.card (Fin m) := Nat.card_congr
                (Equiv.ofInjective (Sum.inl : Fin m → FamilyCliqueSumVertex m M₀')
                  Sum.inl_injective).symm
          _ = m := Nat.card_fin m
      have hbin := cliqueCount_cliqueSum_natCard
        (isClique_range_inl_familyCliqueSum hM₀' e')
        (hM₀ (Fin.last w))
        (rangeInlEquivClique M₀' (e (Fin.last w)))
      rw [hcardK] at hbin
      have hih := ih hw' hM₀' e'
      dsimp only [M₀', hM₀', e'] at hbin hih
      rw [hcongr, Fin.sum_univ_castSucc]
      have hmul : (w + 1 - 1) * 2 ^ m = (w - 1) * 2 ^ m + 2 ^ m := by
        have hw1 : w = (w - 1) + 1 := by omega
        calc
          (w + 1 - 1) * 2 ^ m = w * 2 ^ m := by simp
          _ = ((w - 1) + 1) * 2 ^ m := by rw [← hw1]
          _ = (w - 1) * 2 ^ m + 2 ^ m := by rw [Nat.add_mul, one_mul]
      omega

end FamilyCliqueSum

end Papers.arxiv_2609_21739
