/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric functions on eventually constant cyclic graphs", arXiv:2604.16255,
   https://arxiv.org/abs/2604.16255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16255.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Functional Subgraph Decomposition and Cycle Enumeration

Establishes the structural decomposition of spanning functional subgraphs of `cyclicDigraph X`
into cyclic parts and rooted in-forests, the Cycle Bijection Lemma, cycle enumeration formulas
for single $N$-cycles and $\lambda$-type permutations, and the resulting partitions and ratio
identities for `eventuallyConstantSet`, `eventuallyNCyclicSet`, and `eventuallyLamCyclicSet`.

## Main declarations

- `tupleEdges_injective`, `isSubgraphFunctionalOn_tupleEdges`,
  `cyclicPart_disjoint_removeOutEdges`, `cyclicPart_union_removeOutEdges`,
  `functional_cyclicPart_mem`, `functional_removeOutEdges_mem`,
  `digraphWeight_eq_prod_of_mem_cyclicSubgraphsOn`, `functionalWithCyclicOnSubsetEquiv`,
  `sum_tupleWeight_functionalWithCyclicOn_subset`, `card_functionalWithCyclicOn_subset`
- `cyclicSubgraphEquivPiBij`, `isNChoiceSet_of_nonempty_cyclicSubgraphsOn`, `compFirstOfBijs`,
  `rightCompBijEquiv`, `cyclicLamSubgraphsOn`, `cyclicNSubgraphsOn`, `IsSingleCycleOn`,
  `isSingleCycle_iff_bij_and_nCycle`
- `card_cyclicSubgraphsOn_of_isNChoiceSet`, `card_cyclicLamSubgraphsOn_mul_eq`,
  `card_cyclicNSubgraphsOn_mul_eq`, `card_cyclicNSubgraphsOn`, `card_cyclicNSubgraphsOn_one`
- `isEventuallyLamCyclic_iff_cyclicPart`, `eventuallyLamCyclicSet_eq_biUnion`,
  `ecLamPoly_eq_sum_nChoiceSets`, `ecNPoly_eq_sum_nChoiceSets`, `ecPoly_eq_sum_choiceSets`,
  `plambda_pn_ratio_nsmul`, `card_eventuallyLamCyclic_ratio_mul`,
  `card_eventuallyNCyclic_eq_sum_nChoiceSets`, `card_nChoiceSets`,
  `card_rootedForestsOn_eq_of_isNChoiceSet`, `card_functionalWithCyclicOn_eq_of_isNChoiceSet`

## Source correspondence

`main.tex` (`arXiv:2604.16255`):
- §2.1–§2.2 (`L523–583`): cyclic/forest decomposition, `Cycle bijection lemma` (`L550–554`),
  `Cyclic forest weight decomposition` (`L568–573`).
- §3.1 (`L764–781`), §4.1 (`L1079–1111`), §5.1 (`L1472–1511`): choice-set decompositions,
  cycle enumeration lemmas, partitions, and ratio identities.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2604_16255

section FunctionalDecomposition

private lemma transGen_mono {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {E₁ E₂ : Finset (CyclicEdge X)} (h : E₁ ⊆ E₂) {a b : Σ i : Fin k, X i}
    (ht : Relation.TransGen (fun x y ↦ ∃ e ∈ E₁,
      (cyclicDigraph X).src e = x ∧ (cyclicDigraph X).tgt e = y) a b) :
    Relation.TransGen (fun x y ↦ ∃ e ∈ E₂,
      (cyclicDigraph X).src e = x ∧ (cyclicDigraph X).tgt e = y) a b :=
  Relation.TransGen.mono (fun _ _ ⟨e, he, hs, ht⟩ ↦ ⟨e, h he, hs, ht⟩) a b ht

private lemma cyclicVertices_cyclicPart {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] (E' : Finset (CyclicEdge X)) :
    cyclicVertices X (cyclicPart X E') = cyclicVertices X E' := by
  have hcyc {a b} (hab : Relation.TransGen (fun x y ↦ ∃ e ∈ E', (cyclicDigraph X).src e = x ∧
      (cyclicDigraph X).tgt e = y) a b) (hba : Relation.ReflTransGen (fun x y ↦ ∃ e ∈ E',
      (cyclicDigraph X).src e = x ∧ (cyclicDigraph X).tgt e = y) b a) :
      Relation.TransGen (fun x y ↦ ∃ e ∈ cyclicPart X E',
        (cyclicDigraph X).src e = x ∧ (cyclicDigraph X).tgt e = y) a b := by
    induction hab with
    | @single c h =>
      rcases h with ⟨e, he, hs, ht⟩; exact .single ⟨e, (mem_cyclicPart E' e).mpr ⟨he, hs ▸
        (mem_cyclicVertices E' _).mpr
          (Relation.TransGen.head'_iff.mpr ⟨c, ⟨e, he, hs, ht⟩, hba⟩)⟩, hs, ht⟩
    | @tail c d hbc hcd ih =>
      rcases hcd with ⟨e, he, hs, ht⟩
      exact (ih (.head ⟨e, he, hs, ht⟩ hba)).tail ⟨e, (mem_cyclicPart E' e).mpr ⟨he, hs ▸
        (mem_cyclicVertices E' _).mpr
          ((Relation.TransGen.head'_iff.mpr ⟨d, ⟨e, he, hs, ht⟩, hba⟩).trans hbc)⟩, hs, ht⟩
  exact Finset.ext fun _ ↦ by simpa only [mem_cyclicVertices] using
    ⟨transGen_mono fun e he ↦ ((mem_cyclicPart E' e).mp he).1, fun hu ↦ hcyc hu .refl⟩

/-- `tupleEdges` is injective. -/
theorem tupleEdges_injective {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] : Function.Injective (tupleEdges (k := k) (X := X)) := fun _ _ h ↦
  funext fun i ↦ funext fun x ↦ (mem_tupleEdges _ ⟨i, x, _⟩).mp (h ▸ (mem_tupleEdges _ _).mpr rfl)

/-- Every `tupleEdges f` is a spanning functional subgraph of `cyclicDigraph X` on
`Finset.univ`. -/
theorem isSubgraphFunctionalOn_tupleEdges {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : CyclicTuple X) :
    IsSubgraphFunctionalOn X Finset.univ (tupleEdges f) :=
  (isSubgraphFunctionalOn_def X Finset.univ (tupleEdges f)).mpr
    ⟨fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun ⟨i, x⟩ _ ↦ ⟨⟨i, x, f i x⟩,
      ⟨(mem_tupleEdges f _).mpr rfl, cyclicDigraph_src X _⟩, fun ⟨j, u, v⟩ ⟨he, hs⟩ ↦ by
        simp only [cyclicDigraph_src] at hs; obtain rfl : j = i := congrArg Sigma.fst hs
        obtain rfl : u = x := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
        have hv : v = f j u := (mem_tupleEdges f ⟨j, u, v⟩).mp he; rw [hv]⟩⟩

/-- `cyclicPart X E'` and `removeOutEdges X (cyclicVertices X E') E'` are disjoint. -/
theorem cyclicPart_disjoint_removeOutEdges {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] (E' : Finset (CyclicEdge X)) :
    Disjoint (cyclicPart X E') (removeOutEdges X (cyclicVertices X E') E') :=
  Finset.disjoint_left.mpr fun _ hc hr ↦
    ((mem_removeOutEdges _ _ _).mp hr).2 ((mem_cyclicPart _ _).mp hc).2

/-- `cyclicPart X E'` and `removeOutEdges X (cyclicVertices X E') E'` partition `E'`. -/
theorem cyclicPart_union_removeOutEdges {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (E' : Finset (CyclicEdge X)) :
    cyclicPart X E' ∪ removeOutEdges X (cyclicVertices X E') E' = E' := by
  ext e; simp only [Finset.mem_union, mem_cyclicPart, mem_removeOutEdges]; tauto

/-- `cyclicPart X (tupleEdges f)` belongs to
`cyclicSubgraphsOn X (cyclicVertices X (tupleEdges f))`. -/
theorem functional_cyclicPart_mem {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (f : CyclicTuple X) :
    cyclicPart X (tupleEdges f) ∈ cyclicSubgraphsOn X (cyclicVertices X (tupleEdges f)) := by
  have hf := (isSubgraphFunctionalOn_def X Finset.univ (tupleEdges f)).mp
    (isSubgraphFunctionalOn_tupleEdges f)
  rw [mem_cyclicSubgraphsOn]; refine ⟨(isSubgraphFunctionalOn_def X _ _).mpr ⟨?_, ?_⟩,
    cyclicVertices_cyclicPart X (tupleEdges f)⟩
  · intro e he; obtain ⟨hef, hsrc⟩ := (mem_cyclicPart (tupleEdges f) e).mp he
    refine ⟨hsrc, ?_⟩; rw [mem_cyclicVertices] at hsrc ⊢
    obtain ⟨w, ⟨e', he', hs', ht'⟩, hwu⟩ := Relation.TransGen.head'_iff.mp hsrc
    have heq : e' = e := (hf.2 _ (Finset.mem_univ _)).unique ⟨he', hs'⟩ ⟨hef, rfl⟩
    subst heq; rw [← ht'] at hwu; exact Relation.TransGen.tail' hwu ⟨e', he', hs', rfl⟩
  · intro u hu; obtain ⟨e, ⟨hef, hs⟩, huq⟩ := hf.2 u (Finset.mem_univ u)
    exact ⟨e, ⟨(mem_cyclicPart _ _).mpr ⟨hef, hs.symm ▸ hu⟩, hs⟩,
      fun e' ⟨he', hs'⟩ ↦ huq e' ⟨((mem_cyclicPart _ _).mp he').1, hs'⟩⟩

/-- Removing outgoing edges from `cyclicVertices X (tupleEdges f)` yields a rooted in-forest. -/
theorem functional_removeOutEdges_mem {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : CyclicTuple X) :
    removeOutEdges X (cyclicVertices X (tupleEdges f)) (tupleEdges f) ∈
      rootedForestsOn X (cyclicVertices X (tupleEdges f)) := by
  have hf := (isSubgraphFunctionalOn_def X Finset.univ (tupleEdges f)).mp
    (isSubgraphFunctionalOn_tupleEdges f)
  rw [mem_rootedForestsOn]; refine ⟨(DirectedMultigraph.isInForest_def _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun v e₁ he₁ e₂ he₂ hs₁ hs₂ ↦ (hf.2 v (Finset.mem_univ v)).unique
      ⟨((mem_removeOutEdges _ _ _).mp he₁).1, hs₁⟩
      ⟨((mem_removeOutEdges _ _ _).mp he₂).1, hs₂⟩
  · intro v hcyc; obtain ⟨_, ⟨e, heF, hs, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hcyc
    exact ((mem_removeOutEdges _ _ _).mp heF).2 (hs.symm ▸ (mem_cyclicVertices _ _).mpr
      (transGen_mono (fun e he ↦ ((mem_removeOutEdges _ _ _).mp he).1) hcyc))
  · ext v; rw [DirectedMultigraph.mem_inForestRoots, DirectedMultigraph.isInForestRoot_def]
    refine ⟨fun hv ↦ by_contra fun hvU ↦ ?_,
      fun hv e heF hs ↦ ((mem_removeOutEdges _ _ _).mp heF).2 (hs.symm ▸ hv)⟩
    obtain ⟨e, ⟨hef, hs⟩, -⟩ := hf.2 v (Finset.mem_univ v)
    exact hv e ((mem_removeOutEdges _ _ _).mpr ⟨hef, hs.symm ▸ hvU⟩) hs

private theorem existsUnique_tgt_of_mem_cyclicSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hC : C ∈ cyclicSubgraphsOn X U) :
    ∀ u ∈ U, ∃! e ∈ C, (cyclicDigraph X).tgt e = u := by classical
  obtain ⟨hfunc, hverts⟩ := (mem_cyclicSubgraphsOn U C).mp hC
  rw [isSubgraphFunctionalOn_def] at hfunc
  have hcard : C.card = U.card := Finset.card_bij (fun e _ ↦ (cyclicDigraph X).src e)
    (fun e he ↦ (hfunc.1 e he).1)
    (fun e₁ he₁ e₂ he₂ hs ↦ (hfunc.2 _ (hfunc.1 e₁ he₁).1).unique ⟨he₁, rfl⟩ ⟨he₂, hs.symm⟩)
    (fun u hu ↦ let ⟨e, ⟨he, hs⟩, _⟩ := hfunc.2 u hu; ⟨e, he, hs⟩)
  have hbij := (Fintype.bijective_iff_surjective_and_card
    (fun e : C ↦ (⟨(cyclicDigraph X).tgt e.1, (hfunc.1 e.1 e.2).2⟩ : U))).mpr
    ⟨fun ⟨u, hu⟩ ↦ by
      obtain ⟨_, -, ⟨e, he, -, ht⟩⟩ :=
        Relation.TransGen.tail'_iff.mp ((mem_cyclicVertices C u).mp (hverts.symm ▸ hu))
      exact ⟨⟨e, he⟩, Subtype.ext ht⟩, by simp [hcard]⟩
  intro u hu; obtain ⟨⟨e, he⟩, hfe⟩ := hbij.surjective ⟨u, hu⟩
  exact ⟨e, ⟨he, congrArg Subtype.val hfe⟩, fun e' ⟨he', ht'⟩ ↦ congrArg Subtype.val
    (hbij.injective (a₁ := ⟨e', he'⟩) (a₂ := ⟨e, he⟩)
      (Subtype.ext (ht'.trans (congrArg Subtype.val hfe).symm)))⟩

/-- Every cyclic subgraph `C ∈ cyclicSubgraphsOn X U` has target-vertex weight `∏ u ∈ U, w u`. -/
theorem digraphWeight_eq_prod_of_mem_cyclicSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] {R : Type*} [CommSemiring R] (w : (Σ i : Fin k, X i) → R)
    {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hC : C ∈ cyclicSubgraphsOn X U) : digraphWeight X w C = ∏ u ∈ U, w u := by
  have hfunc := (isSubgraphFunctionalOn_def X U C).mp ((mem_cyclicSubgraphsOn U C).mp hC).1
  have huniq := existsUnique_tgt_of_mem_cyclicSubgraphsOn hC; rw [digraphWeight_def]
  exact Finset.prod_bij (fun e _ ↦ (cyclicDigraph X).tgt e) (fun e he ↦ (hfunc.1 e he).2)
    (fun e₁ he₁ e₂ he₂ ht ↦ (huniq _ (hfunc.1 e₁ he₁).2).unique ⟨he₁, rfl⟩ ⟨he₂, ht.symm⟩)
    (fun u hu ↦ let ⟨e, ⟨he, ht⟩, _⟩ := huniq u hu; ⟨e, he, ht⟩) (fun _ _ ↦ rfl)

private lemma cyclic_forest_union_props {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {U : Finset (Σ i : Fin k, X i)}
    {C F : Finset (CyclicEdge X)} (hC : C ∈ cyclicSubgraphsOn X U)
    (hF : F ∈ rootedForestsOn X U) :
    (∀ p : Σ i : Fin k, X i, ∃! e ∈ C ∪ F, (cyclicDigraph X).src e = p) ∧
      cyclicVertices X (C ∪ F) = U ∧ cyclicPart X (C ∪ F) = C ∧
      removeOutEdges X U (C ∪ F) = F := by
  obtain ⟨hCfunc, hCverts⟩ := (mem_cyclicSubgraphsOn U C).mp hC
  rw [isSubgraphFunctionalOn_def] at hCfunc
  obtain ⟨hFfor, hFroots⟩ := (mem_rootedForestsOn U F).mp hF
  have hFsrc e (heF : e ∈ F) : (cyclicDigraph X).src e ∉ U := fun hsU ↦
    ((DirectedMultigraph.isInForestRoot_def _ _ _).mp
      ((DirectedMultigraph.mem_inForestRoots _ _ _).mp (hFroots ▸ hsU))) e heF rfl
  have huniq p : ∃! e ∈ C ∪ F, (cyclicDigraph X).src e = p := by
    by_cases hp : p ∈ U
    · obtain ⟨e, ⟨heC, hs⟩, hu⟩ := hCfunc.2 p hp
      exact ⟨e, ⟨Finset.mem_union_left _ heC, hs⟩, fun e' ⟨he', hs'⟩ ↦
        (Finset.mem_union.mp he').elim (fun h ↦ hu e' ⟨h, hs'⟩)
          fun h ↦ absurd (hs' ▸ hp) (hFsrc e' h)⟩
    · have hnr : p ∉ (cyclicDigraph X).inForestRoots F := hFroots ▸ hp
      rw [DirectedMultigraph.mem_inForestRoots, DirectedMultigraph.isInForestRoot_def] at hnr
      push Not at hnr; obtain ⟨e, heF, hs⟩ := hnr
      exact ⟨e, ⟨Finset.mem_union_right _ heF, hs⟩, fun e' ⟨he', hs'⟩ ↦
        (Finset.mem_union.mp he').elim (fun h ↦ absurd (hs' ▸ (hCfunc.1 e' h).1) hp)
          fun h ↦ ((DirectedMultigraph.isInForest_def _ _).mp hFfor).1 p e' h e heF hs' hs⟩
  have hnotmem {a b : Σ i : Fin k, X i} (hab : Relation.TransGen (fun x y ↦ ∃ e ∈ C ∪ F,
      (cyclicDigraph X).src e = x ∧ (cyclicDigraph X).tgt e = y) a b) (hb : b ∉ U) :
      a ∉ U ∧ Relation.TransGen (fun x y ↦ ∃ e ∈ F,
        (cyclicDigraph X).src e = x ∧ (cyclicDigraph X).tgt e = y) a b := by
    induction hab with
    | single hs =>
      rcases hs with ⟨e, he, hs, ht⟩; exact (Finset.mem_union.mp he).elim
        (fun h ↦ absurd (ht ▸ (hCfunc.1 e h).2) hb)
        fun h ↦ ⟨hs ▸ hFsrc e h, .single ⟨e, h, hs, ht⟩⟩
    | tail _ hcd ih =>
      rcases hcd with ⟨e, he, hs, ht⟩; exact (Finset.mem_union.mp he).elim
        (fun h ↦ absurd (ht ▸ (hCfunc.1 e h).2) hb)
        fun h ↦ let ⟨haU, hFac⟩ := ih (hs ▸ hFsrc e h); ⟨haU, hFac.tail ⟨e, h, hs, ht⟩⟩
  have hverts : cyclicVertices X (C ∪ F) = U := Finset.ext fun v ↦ by
    simp only [mem_cyclicVertices]
    exact ⟨fun hv ↦ by_contra fun hvU ↦ ((DirectedMultigraph.isInForest_def _ _).mp hFfor).2 v
      (hnotmem hv hvU).2,
      fun hv ↦ transGen_mono Finset.subset_union_left
        ((mem_cyclicVertices C v).mp (hCverts.symm ▸ hv))⟩
  refine ⟨huniq, hverts, ?_, ?_⟩ <;> ext e <;>
    simp only [mem_cyclicPart, mem_removeOutEdges, hverts, Finset.mem_union]
  · exact ⟨fun ⟨he, hsU⟩ ↦ he.elim id fun h ↦ absurd hsU (hFsrc e h),
      fun heC ↦ ⟨Or.inl heC, (hCfunc.1 e heC).1⟩⟩
  · exact ⟨fun ⟨he, hsU⟩ ↦ he.elim (fun h ↦ absurd (hCfunc.1 e h).1 hsU) id,
      fun heF ↦ ⟨Or.inr heF, hFsrc e heF⟩⟩

private noncomputable def tupleOfCyclicForest {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {U : Finset (Σ i : Fin k, X i)}
    {C F : Finset (CyclicEdge X)} (hC : C ∈ cyclicSubgraphsOn X U)
    (hF : F ∈ rootedForestsOn X U) : { f : CyclicTuple X // tupleEdges f = C ∪ F } := by
  have huniq := (cyclic_forest_union_props hC hF).1
  let g i x := Classical.choose (huniq ⟨i, x⟩).exists
  have hg i x : g i x ∈ C ∪ F ∧ (cyclicDigraph X).src (g i x) = ⟨i, x⟩ :=
    Classical.choose_spec (huniq ⟨i, x⟩).exists
  let f : CyclicTuple X := fun i x ↦ cast (congrArg (fun j ↦ X (j + 1))
    (by simpa [cyclicDigraph_src] using congrArg Sigma.fst (hg i x).2)) (g i x).2.2
  refine ⟨f, Finset.ext fun ⟨i, x, y⟩ ↦ ?_⟩; rw [mem_tupleEdges]; have hs := hg i x
  rcases hge : g i x with ⟨j, u, v⟩; rw [hge] at hs
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp (by simpa [cyclicDigraph_src] using hs.2)
  subst h1; obtain rfl : u = x := eq_of_heq h2
  have hfv : f j u = v := by dsimp only [f]; exact eq_of_heq ((cast_heq _ _).trans (by rw [hge]))
  dsimp only; rw [hfv]
  exact ⟨fun hy ↦ hy ▸ hs.1, fun he ↦ congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp
    ((huniq ⟨j, u⟩).unique ⟨he, cyclicDigraph_src X _⟩ ⟨hs.1, cyclicDigraph_src X _⟩)).2)⟩

/-- Explicit equivalence between `D' := (functionalWithCyclicOn X U).filter (fun f ↦ cyclicPart
X (tupleEdges f) ∈ C')` and `C' × rootedForestsOn X U` for any `C' ⊆ cyclicSubgraphsOn X U`. -/
noncomputable def functionalWithCyclicOnSubsetEquiv {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i))
    {C' : Finset (Finset (CyclicEdge X))} (hC' : C' ⊆ cyclicSubgraphsOn X U) :
    ↥((functionalWithCyclicOn X U).filter (fun f ↦ cyclicPart X (tupleEdges f) ∈ C')) ≃
      C' × rootedForestsOn X U where
  toFun f := have hU := (mem_functionalWithCyclicOn U f.1).mp (Finset.mem_filter.mp f.2).1
    (⟨cyclicPart X (tupleEdges f.1), (Finset.mem_filter.mp f.2).2⟩,
      ⟨removeOutEdges X U (tupleEdges f.1),
        by have h := functional_removeOutEdges_mem f.1; rwa [hU] at h⟩)
  invFun p := let res := tupleOfCyclicForest (hC' p.1.2) p.2.2
    have hp := cyclic_forest_union_props (hC' p.1.2) p.2.2
    ⟨res.1, Finset.mem_filter.mpr ⟨(mem_functionalWithCyclicOn U res.1).mpr
      (by rw [res.2, hp.2.1]), by rw [res.2, hp.2.2.1]; exact p.1.2⟩⟩
  left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| tupleEdges_injective <| by
    have hU := (mem_functionalWithCyclicOn U f).mp (Finset.mem_filter.mp hf).1
    have hrem := functional_removeOutEdges_mem f; rw [hU] at hrem
    have hpart := cyclicPart_union_removeOutEdges X (tupleEdges f); rw [hU] at hpart
    exact (tupleOfCyclicForest (hC' (Finset.mem_filter.mp hf).2) hrem).2.trans hpart
  right_inv p := have hp := cyclic_forest_union_props (hC' p.1.2) p.2.2
    have ht := (tupleOfCyclicForest (hC' p.1.2) p.2.2).2
    Prod.ext (Subtype.ext <| (congrArg (cyclicPart X) ht).trans hp.2.2.1)
      (Subtype.ext <| (congrArg (removeOutEdges X U) ht).trans hp.2.2.2)

/-- Under `functionalWithCyclicOnSubsetEquiv`, `tupleEdges f` is the union of the cyclic
component and forest component. -/
theorem functionalWithCyclicOnSubsetEquiv_tupleEdges {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i))
    {C' : Finset (Finset (CyclicEdge X))} (hC' : C' ⊆ cyclicSubgraphsOn X U)
    (f : ↥((functionalWithCyclicOn X U).filter (fun g ↦ cyclicPart X (tupleEdges g) ∈ C'))) :
    tupleEdges f.1 = (functionalWithCyclicOnSubsetEquiv U hC' f).1.1 ∪
      (functionalWithCyclicOnSubsetEquiv U hC' f).2.1 := by
  have h := cyclicPart_union_removeOutEdges X (tupleEdges f.1)
  rw [(mem_functionalWithCyclicOn U f.1).mp (Finset.mem_filter.mp f.2).1] at h; exact h.symm

/-- Under `functionalWithCyclicOnSubsetEquiv`, the cyclic and forest components are disjoint. -/
theorem functionalWithCyclicOnSubsetEquiv_disjoint {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i))
    {C' : Finset (Finset (CyclicEdge X))} (hC' : C' ⊆ cyclicSubgraphsOn X U)
    (f : ↥((functionalWithCyclicOn X U).filter (fun g ↦ cyclicPart X (tupleEdges g) ∈ C'))) :
    Disjoint (functionalWithCyclicOnSubsetEquiv U hC' f).1.1
      (functionalWithCyclicOnSubsetEquiv U hC' f).2.1 := by
  have h := cyclicPart_disjoint_removeOutEdges X (tupleEdges f.1)
  rwa [(mem_functionalWithCyclicOn U f.1).mp (Finset.mem_filter.mp f.2).1] at h

/-- Under `functionalWithCyclicOnSubsetEquiv`, `tupleWeight` factors into `(∏ u ∈ U, w u)` and
the weight of the rooted in-forest. -/
theorem tupleWeight_functionalWithCyclicOnSubsetEquiv {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommSemiring R]
    (w : (Σ i : Fin k, X i) → R) (U : Finset (Σ i : Fin k, X i))
    {C' : Finset (Finset (CyclicEdge X))} (hC' : C' ⊆ cyclicSubgraphsOn X U)
    (f : ↥((functionalWithCyclicOn X U).filter (fun g ↦ cyclicPart X (tupleEdges g) ∈ C'))) :
    tupleWeight X w f.1 = (∏ u ∈ U, w u) *
      digraphWeight X w (functionalWithCyclicOnSubsetEquiv U hC' f).2.1 := by
  rw [← digraphWeight_tupleEdges, functionalWithCyclicOnSubsetEquiv_tupleEdges U hC' f,
    digraphWeight_union X w (functionalWithCyclicOnSubsetEquiv_disjoint U hC' f),
    digraphWeight_eq_prod_of_mem_cyclicSubgraphsOn w
      (hC' (functionalWithCyclicOnSubsetEquiv U hC' f).1.2)]

/-- **Cyclic forest weight decomposition**: for any `U` and `C' ⊆ cyclicSubgraphsOn X U`, the
weight sum over `D'` factors as `|C'| * (∏ u ∈ U, w u) * ∑ F ∈ rootedForestsOn X U, w(F)`. -/
theorem sum_tupleWeight_functionalWithCyclicOn_subset {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommSemiring R]
    (w : (Σ i : Fin k, X i) → R) (U : Finset (Σ i : Fin k, X i))
    {C' : Finset (Finset (CyclicEdge X))} (hC' : C' ⊆ cyclicSubgraphsOn X U) :
    ∑ f ∈ (functionalWithCyclicOn X U).filter (fun f ↦ cyclicPart X (tupleEdges f) ∈ C'),
        tupleWeight X w f =
      (C'.card : R) * (∏ u ∈ U, w u) *
        ∑ F ∈ rootedForestsOn X U, digraphWeight X w F := by
  rw [← Finset.sum_coe_sort, Fintype.sum_equiv (functionalWithCyclicOnSubsetEquiv U hC') _
    (fun cf ↦ (∏ u ∈ U, w u) * digraphWeight X w cf.2.1)
    (fun f ↦ tupleWeight_functionalWithCyclicOnSubsetEquiv w U hC' f), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    ← Finset.sum_coe_sort (rootedForestsOn X U), ← Finset.mul_sum, mul_assoc]

/-- Cardinality of `D' := (functionalWithCyclicOn X U).filter (fun f ↦ cyclicPart X
(tupleEdges f) ∈ C')`. -/
theorem card_functionalWithCyclicOn_subset {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i))
    {C' : Finset (Finset (CyclicEdge X))} (hC' : C' ⊆ cyclicSubgraphsOn X U) :
    ((functionalWithCyclicOn X U).filter (fun f ↦ cyclicPart X (tupleEdges f) ∈ C')).card =
      C'.card * (rootedForestsOn X U).card := by
  have h := Fintype.card_congr (functionalWithCyclicOnSubsetEquiv U hC')
  rwa [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at h

end FunctionalDecomposition

section CycleBijection

private lemma fin_one_add_sub_one (k : ℕ) [NeZero k] : (1 : Fin k) + Fin.ofNat k (k - 1) = 0 :=
  Fin.ext (by change ((1 : Fin k).val + (k - 1) % k) % k = 0; rw [Fin.val_one',
    Nat.mod_add_mod, Nat.add_mod_mod, add_comm, Nat.sub_add_cancel (NeZero.pos k), Nat.mod_self])
private lemma fin_last_add_one (k : ℕ) [NeZero k] :
    (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ : Fin k) + 1 = 0 :=
  Fin.ext (by change ((k - 1) + (1 : Fin k).val) % k = 0; rw [Fin.val_one', Nat.add_mod_mod,
    Nat.sub_add_cancel (NeZero.pos k), Nat.mod_self])
private lemma sigma_tgt_cast {k : ℕ} [NeZero k] {X : Fin k → Type*} {i : Fin k}
    (e : CyclicEdge X) (he1 : e.1 = i) :
    (⟨i + 1, cast (congrArg (fun j ↦ X (j + 1)) he1) e.2.2⟩ : Σ j, X j) =
      (cyclicDigraph X).tgt e := by
  rcases e with ⟨j, u, v⟩; dsimp only at he1; subst he1; rw [cast_eq, cyclicDigraph_tgt]
private lemma sigma_cast_type {k : ℕ} {S : Fin k → Type*} {i j : Fin k} (h : i = j) (x : S i) :
    (⟨j, Equiv.cast (congrArg S h) x⟩ : Σ l, S l) = ⟨i, x⟩ := by cases h; rfl
private lemma sigma_cast_slice {k : ℕ} {X : Fin k → Type*} {U : Finset (Σ i : Fin k, X i)}
    {i j : Fin k} (h : i = j) (y : compSlice U i) :
    (⟨i, y.1⟩ : Σ l, X l) = ⟨j, (Equiv.cast (congrArg (fun l ↦ compSlice U l) h) y).1⟩ := by
  cases h; rfl
private lemma fin_cycle_le {k : ℕ} [NeZero k] (c : Fin k → ℕ)
    (h : ∀ j, c j ≤ c (j + 1)) (i : Fin k) : c (i + 1) ≤ c i := by
  have hcyc : ∀ m, c (i + 1) ≤ c (i + 1 + Fin.ofNat k m) := Nat.rec
    (by rw [show Fin.ofNat k 0 = 0 from Fin.ext (Nat.zero_mod k), add_zero])
    fun m ih ↦ by rw [show Fin.ofNat k (m + 1) = Fin.ofNat k m + 1 from
      Fin.ext (by simp [Fin.add_def, Nat.add_mod]), ← add_assoc]; exact ih.trans (h _)
  have := hcyc (k - 1); rwa [add_assoc, fin_one_add_sub_one, add_zero] at this

private lemma compSlice_card_const_of_bijs {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1)) :
    IsNChoiceSet (compSlice U 0).card U := (isNChoiceSet_def _ _).mpr fun i ↦ by
  have hstep j : (compSlice U j).card = (compSlice U (j + 1)).card := by
    simpa [Fintype.card_coe] using Fintype.card_congr (g j)
  have hind : ∀ m : ℕ, (compSlice U (Fin.ofNat k m)).card = (compSlice U 0).card :=
    Nat.rec (congrArg (fun j ↦ (compSlice U j).card) (Fin.ext (Nat.zero_mod k)))
      fun m ih ↦ by rw [show Fin.ofNat k (m + 1) = Fin.ofNat k m + 1 from
        Fin.ext (by simp [Fin.add_def, Nat.add_mod]), ← hstep, ih]
  rw [← (by rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] : Fin.ofNat k i.1 = i)]
  exact hind i.1

/-- Slice map `compSlice U i → compSlice U (i + 1)` induced by a functional subgraph `C`. -/
noncomputable def inducedSliceMap {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hfunc : IsSubgraphFunctionalOn X U C) (i : Fin k) : compSlice U i → compSlice U (i + 1) :=
  fun x ↦ by classical
    have hex := ((isSubgraphFunctionalOn_def X U C).mp hfunc).2 ⟨i, x.1⟩
      ((mem_compSlice U i x.1).mp x.2)
    have hs := Classical.choose_spec hex.exists
    have he1 : (Classical.choose hex.exists).1 = i := by
      simpa [cyclicDigraph_src] using congrArg Sigma.fst hs.2
    exact ⟨cast (congrArg (fun j ↦ X (j + 1)) he1) (Classical.choose hex.exists).2.2,
      (mem_compSlice U (i + 1) _).mpr ((sigma_tgt_cast _ he1).symm ▸
        (((isSubgraphFunctionalOn_def X U C).mp hfunc).1 _ hs.1).2)⟩

/-- Characterization of `inducedSliceMap` via edges of `C`. -/
theorem inducedSliceMap_spec {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hfunc : IsSubgraphFunctionalOn X U C) (i : Fin k) (x : compSlice U i) :
    (⟨i, x.1, (inducedSliceMap hfunc i x).1⟩ : CyclicEdge X) ∈ C := by classical
  have hex := ((isSubgraphFunctionalOn_def X U C).mp hfunc).2 ⟨i, x.1⟩
    ((mem_compSlice U i x.1).mp x.2)
  set e := Classical.choose hex.exists
  have hs : e ∈ C ∧ (cyclicDigraph X).src e = ⟨i, x.1⟩ := Classical.choose_spec hex.exists
  change (⟨i, x.1, cast (congrArg (fun j ↦ X (j + 1))
    (by simpa [cyclicDigraph_src] using congrArg Sigma.fst hs.2)) e.2.2⟩ : CyclicEdge X) ∈ C
  rcases e with ⟨j, u, v⟩
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp (by simpa [cyclicDigraph_src] using hs.2)
  subst h1; obtain rfl : u = x.1 := eq_of_heq h2; rw [cast_eq]; exact hs.1

private lemma inducedSliceMap_eq_iff {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hfunc : IsSubgraphFunctionalOn X U C) {i : Fin k} (x : compSlice U i)
    (y : compSlice U (i + 1)) :
    inducedSliceMap hfunc i x = y ↔ (⟨i, x.1, y.1⟩ : CyclicEdge X) ∈ C :=
  ⟨fun h ↦ h ▸ inducedSliceMap_spec hfunc i x, fun hmem ↦ Subtype.ext (congrArg Prod.snd
    (eq_of_heq (Sigma.mk.inj_iff.mp ((((isSubgraphFunctionalOn_def X U C).mp hfunc).2 ⟨i, x.1⟩
      ((mem_compSlice U i x.1).mp x.2)).unique ⟨inducedSliceMap_spec hfunc i x,
      cyclicDigraph_src X _⟩ ⟨hmem, cyclicDigraph_src X _⟩)).2))⟩

private lemma inducedSliceMap_bijective_of_mem {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hC : C ∈ cyclicSubgraphsOn X U) (i : Fin k) :
    Function.Bijective (inducedSliceMap ((mem_cyclicSubgraphsOn U C).mp hC).1 i) := by
  have hfunc := ((mem_cyclicSubgraphsOn U C).mp hC).1
  have huniq := existsUnique_tgt_of_mem_cyclicSubgraphsOn hC
  have hinj j : Function.Injective (inducedSliceMap hfunc j) := fun x₁ x₂ h ↦
    Subtype.ext (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp ((huniq _
      ((mem_compSlice U (j + 1) _).mp (inducedSliceMap hfunc j x₂).2)).unique
      ⟨inducedSliceMap_spec hfunc j x₁, by rw [cyclicDigraph_tgt, h]⟩
      ⟨inducedSliceMap_spec hfunc j x₂, cyclicDigraph_tgt X _⟩)).2))
  have hle j : (compSlice U j).card ≤ (compSlice U (j + 1)).card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ (hinj j)
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj i, by simp [Fintype.card_coe, le_antisymm (hle i) (fin_cycle_le _ hle i)]⟩

private noncomputable def edgeFinsetOfBijs {k : ℕ} [NeZero k] {X : Fin k → Type*}
    (U : Finset (Σ i : Fin k, X i)) (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1)) :
    Finset (CyclicEdge X) :=
  (Finset.univ : Finset (Fin k)).disjiUnion
    (fun i ↦ (compSlice U i).attach.map ⟨fun x ↦ ⟨i, x.1, (g i x).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2))⟩)
    (fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦ by
      rcases Finset.mem_map.mp hi with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hj with ⟨_, _, hy⟩; exact hij (congrArg Sigma.fst hy).symm)

private lemma mem_edgeFinsetOfBijs {k : ℕ} [NeZero k] {X : Fin k → Type*}
    (U : Finset (Σ i : Fin k, X i)) (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1))
    (e : CyclicEdge X) :
    e ∈ edgeFinsetOfBijs U g ↔
      ∃ hx : e.2.1 ∈ compSlice U e.1, e.2.2 = (g e.1 ⟨e.2.1, hx⟩).1 := by
  constructor
  · intro he; rcases Finset.mem_disjiUnion.mp he with ⟨_, -, hi⟩
    rcases Finset.mem_map.mp hi with ⟨⟨x, hx⟩, -, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx, h2⟩; refine Finset.mem_disjiUnion.mpr ⟨e.1, Finset.mem_univ _,
      Finset.mem_map.mpr ⟨⟨e.2.1, hx⟩, Finset.mem_attach _ _, ?_⟩⟩
    rcases e with ⟨i, u, v⟩; dsimp only at h2; rw [h2]; rfl

private lemma edgeFinsetOfBijs_mem_cyclicSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] (U : Finset (Σ i : Fin k, X i))
    (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1)) :
    edgeFinsetOfBijs U g ∈ cyclicSubgraphsOn X U := by classical
  rw [mem_cyclicSubgraphsOn]; refine ⟨(isSubgraphFunctionalOn_def X U _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro e he; obtain ⟨hx, h2⟩ := (mem_edgeFinsetOfBijs U g e).mp he
    exact ⟨by rw [cyclicDigraph_src]; exact (mem_compSlice U e.1 e.2.1).mp hx,
      by rw [cyclicDigraph_tgt, h2]; exact (mem_compSlice U (e.1 + 1) _).mp (g e.1 ⟨_, hx⟩).2⟩
  · rintro ⟨i, x⟩ hu; have hx := (mem_compSlice U i x).mpr hu
    refine ⟨⟨i, x, (g i ⟨x, hx⟩).1⟩, ⟨(mem_edgeFinsetOfBijs U g _).mpr ⟨hx, rfl⟩,
      cyclicDigraph_src X _⟩, fun ⟨j, u, v⟩ ⟨he, hs⟩ ↦ ?_⟩
    simp only [cyclicDigraph_src] at hs; obtain rfl : j = i := congrArg Sigma.fst hs
    obtain rfl : u = x := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    obtain ⟨_, hv⟩ := (mem_edgeFinsetOfBijs U g ⟨j, u, v⟩).mp he; dsimp only at hv; rw [hv]
  · ext u; rw [mem_cyclicVertices]; constructor
    · intro hcyc; obtain ⟨_, ⟨e, he, hs, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hcyc
      exact hs ▸ cyclicDigraph_src X e ▸
        (mem_compSlice U e.1 e.2.1).mp ((mem_edgeFinsetOfBijs U g e).mp he).1
    · intro hu
      let φ (v : U) : U := ⟨⟨v.1.1 + 1, (g v.1.1 ⟨v.1.2, (mem_compSlice U _ _).mpr v.2⟩).1⟩,
        (mem_compSlice U _ _).mp (g v.1.1 ⟨v.1.2, (mem_compSlice U _ _).mpr v.2⟩).2⟩
      let τ := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨fun ⟨⟨i, x⟩, _⟩ ⟨⟨j, y⟩, _⟩ hxy ↦ by
          obtain rfl : i = j := add_right_cancel (congrArg (fun z : U ↦ z.1.1) hxy)
          exact Subtype.ext (congrArg (Sigma.mk i) (congrArg Subtype.val ((g i).injective
            (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp
              (congrArg Subtype.val hxy)).2))))), rfl⟩)
      have h1 (w : U) : ∃ e ∈ edgeFinsetOfBijs U g,
          (cyclicDigraph X).src e = w.1 ∧ (cyclicDigraph X).tgt e = (τ w).1 :=
        let hw := (mem_compSlice U w.1.1 w.1.2).mpr w.2
        ⟨⟨w.1.1, w.1.2, (g w.1.1 ⟨w.1.2, hw⟩).1⟩, (mem_edgeFinsetOfBijs U g _).mpr ⟨hw, rfl⟩,
          cyclicDigraph_src X _, by simp [τ, φ, cyclicDigraph_tgt]⟩
      have hstep : ∀ n : ℕ, Relation.TransGen (fun x y ↦ ∃ e ∈ edgeFinsetOfBijs U g,
          (cyclicDigraph X).src e = x ∧ (cyclicDigraph X).tgt e = y) u
          ((τ ^ (n + 1)) ⟨u, hu⟩).1 := Nat.rec (by rw [pow_one]; exact .single (h1 ⟨u, hu⟩))
        fun _ ih ↦ by rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.tail (h1 _)
      have hord := hstep (orderOf τ - 1); rwa [Nat.sub_add_cancel (orderOf_pos τ),
        pow_orderOf_eq_one τ, Equiv.Perm.one_apply] at hord

/-- Canonical equivalence identifying cyclic subgraphs `C ∈ cyclicSubgraphsOn X U` with
$k$-tuples of bijections `∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1)`. -/
noncomputable def cyclicSubgraphEquivPiBij {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] (U : Finset (Σ i : Fin k, X i)) :
    cyclicSubgraphsOn X U ≃ ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1) where
  toFun C i := Equiv.ofBijective (inducedSliceMap ((mem_cyclicSubgraphsOn U C.1).mp C.2).1 i)
    (inducedSliceMap_bijective_of_mem C.2 i)
  invFun g := ⟨edgeFinsetOfBijs U g, edgeFinsetOfBijs_mem_cyclicSubgraphsOn U g⟩
  left_inv C := Subtype.ext <| Finset.ext fun ⟨i, x, y⟩ ↦ by
    have hfunc := ((mem_cyclicSubgraphsOn U C.1).mp C.2).1; rw [mem_edgeFinsetOfBijs]; constructor
    · rintro ⟨hx, hy⟩; dsimp only at hy; exact (inducedSliceMap_eq_iff hfunc ⟨x, hx⟩
        ⟨y, hy ▸ (inducedSliceMap hfunc i ⟨x, hx⟩).2⟩).mp (Subtype.ext hy.symm)
    · intro heC; have hst := ((isSubgraphFunctionalOn_def X U C.1).mp hfunc).1 ⟨i, x, y⟩ heC
      rw [cyclicDigraph_src, cyclicDigraph_tgt] at hst; have hx := (mem_compSlice U i x).mpr hst.1
      exact ⟨hx, congrArg Subtype.val ((inducedSliceMap_eq_iff hfunc ⟨x, hx⟩
        ⟨y, (mem_compSlice U (i + 1) y).mpr hst.2⟩).mpr heC).symm⟩
  right_inv g := funext fun i ↦ Equiv.ext fun x ↦ Subtype.ext <| congrArg Subtype.val
    ((inducedSliceMap_eq_iff ((mem_cyclicSubgraphsOn U _).mp
      (edgeFinsetOfBijs_mem_cyclicSubgraphsOn U g)).1 x (g i x)).mpr
      ((mem_edgeFinsetOfBijs U g _).mpr ⟨x.2, rfl⟩))

@[simp]
theorem cyclicSubgraphEquivPiBij_edge_mem {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] (U : Finset (Σ i : Fin k, X i)) (C : cyclicSubgraphsOn X U)
    (i : Fin k) (x : compSlice U i) :
    (⟨i, x.1, (cyclicSubgraphEquivPiBij U C i x).1⟩ : CyclicEdge X) ∈ C.1 :=
  inducedSliceMap_spec ((mem_cyclicSubgraphsOn U C.1).mp C.2).1 i x

@[simp]
theorem mem_cyclicSubgraphEquivPiBij_symm {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] (U : Finset (Σ i : Fin k, X i))
    (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1)) (e : CyclicEdge X) :
    e ∈ ((cyclicSubgraphEquivPiBij U).symm g).1 ↔
      ∃ hx : (⟨e.1, e.2.1⟩ : Σ i, X i) ∈ U,
        e.2.2 = (g e.1 ⟨e.2.1, (mem_compSlice U e.1 e.2.1).mpr hx⟩).1 := by
  change e ∈ edgeFinsetOfBijs U g ↔ _; rw [mem_edgeFinsetOfBijs]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨(mem_compSlice U _ _).mp hx, h⟩,
    fun ⟨hx, h⟩ ↦ ⟨(mem_compSlice U _ _).mpr hx, h⟩⟩

/-- If `C ∈ cyclicSubgraphsOn X U`, then `U` is an $N$-choice set with
`N = (compSlice U 0).card`. -/
theorem isNChoiceSet_of_nonempty_cyclicSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hC : C ∈ cyclicSubgraphsOn X U) : IsNChoiceSet (compSlice U 0).card U :=
  compSlice_card_const_of_bijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)

private def prefixBij {k : ℕ} [NeZero k] {S : Fin k → Type*}
    (h : ∀ i : {i : Fin k // i.1 + 1 < k}, S i.1 ≃ S (i.1 + 1)) :
    ∀ (m : ℕ) (hm : m < k), S 0 ≃ S ⟨m, hm⟩
  | 0, _ => Equiv.cast (congrArg S (Fin.ext rfl))
  | m + 1, hm => (prefixBij h m (Nat.lt_of_succ_lt hm)).trans
      ((h ⟨⟨m, Nat.lt_of_succ_lt hm⟩, hm⟩).trans
        (Equiv.cast (congrArg S (Fin.ext (by simp [Fin.add_def, Nat.mod_eq_of_lt hm])))))

/-- Cyclic composition `g_{k-1} ∘ ... ∘ g_0 : compSlice U 0 ≃ compSlice U 0` induced by `g`. -/
def compFirstOfBijs {k : ℕ} [NeZero k] {X : Fin k → Type*} {U : Finset (Σ i : Fin k, X i)}
    (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1)) : Equiv.Perm (compSlice U 0) :=
  let hk : k - 1 < k := Nat.sub_lt (NeZero.pos k) Nat.one_pos
  (prefixBij (S := fun j ↦ ↥(compSlice U j)) (fun i ↦ g i.1) (k - 1) hk).trans
    ((g ⟨k - 1, hk⟩).trans
      (Equiv.cast (congrArg (fun j ↦ ↥(compSlice U j)) (fin_last_add_one k))))

private def rightCompInv {k : ℕ} [NeZero k] {S : Fin k → Type*}
    (h : ∀ i : {i : Fin k // i.1 + 1 < k}, S i.1 ≃ S (i.1 + 1)) (σ : Equiv.Perm (S 0))
    (i : Fin k) : S i ≃ S (i + 1) :=
  if hi : i.1 + 1 < k then h ⟨i, hi⟩
  else
    let hk : k - 1 < k := Nat.sub_lt (NeZero.pos k) Nat.one_pos
    have hli : i = ⟨k - 1, hk⟩ := Fin.ext (by have := i.2; change i.1 = k - 1; omega)
    (Equiv.cast (congrArg S hli)).trans ((prefixBij h (k - 1) hk).symm.trans
      (σ.trans (Equiv.cast (congrArg S (hli ▸ fin_last_add_one k).symm))))

private lemma rightCompInv_last {k : ℕ} [NeZero k] {S : Fin k → Type*}
    (h : ∀ i : {i : Fin k // i.1 + 1 < k}, S i.1 ≃ S (i.1 + 1)) (σ : Equiv.Perm (S 0)) :
    rightCompInv h σ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ =
      (prefixBij h (k - 1) (Nat.sub_lt (NeZero.pos k) Nat.one_pos)).symm.trans
        (σ.trans (Equiv.cast (congrArg S (fin_last_add_one k).symm))) := by
  have hn : ¬ ((⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ : Fin k).1 + 1 < k) := by
    change ¬ (k - 1 + 1 < k); omega
  ext x; simp only [rightCompInv, hn, ↓reduceDIte, Equiv.trans_apply, Equiv.cast_apply, cast_eq]

/-- Right-composition equivalence decomposing `(∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1))`
into the first `k - 1` bijections and `compFirstOfBijs g`. -/
def rightCompBijEquiv {k : ℕ} [NeZero k] {X : Fin k → Type*} (U : Finset (Σ i : Fin k, X i)) :
    (∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1)) ≃
      (∀ i : {i : Fin k // i.1 + 1 < k}, compSlice U i.1 ≃ compSlice U (i.1 + 1)) ×
        Equiv.Perm (compSlice U 0) where
  toFun g := (fun i ↦ g i.1, compFirstOfBijs g)
  invFun p := rightCompInv (S := fun j ↦ ↥(compSlice U j)) p.1 p.2
  left_inv g := funext fun i ↦ Equiv.ext fun x ↦ by
    by_cases hi : i.1 + 1 < k
    · simp [rightCompInv, hi]
    · obtain rfl : i = ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ :=
        Fin.ext (by have := i.2; change i.1 = k - 1; omega)
      dsimp only; rw [rightCompInv_last]
      simp only [compFirstOfBijs, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.cast_apply,
        cast_cast, cast_eq]
  right_inv p := by
    have hpre : (fun i : {i : Fin k // i.1 + 1 < k} ↦
        rightCompInv (S := fun j ↦ ↥(compSlice U j)) p.1 p.2 i.1) = p.1 := by
      funext i; simp only [rightCompInv, i.2, ↓reduceDIte]
    refine Prod.ext hpre (Equiv.ext fun x ↦ ?_)
    dsimp only; simp only [compFirstOfBijs, Equiv.trans_apply, hpre, rightCompInv_last,
      Equiv.symm_apply_apply, Equiv.cast_apply, cast_cast, cast_eq]

/-- Family `𝒞_U^{(λ)}` of cyclic subgraphs on `U` whose induced permutation on `compSlice U 0`
has full cycle type `lam.parts` and `(compSlice U 0).card = N`. -/
noncomputable def cyclicLamSubgraphsOn {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {N : ℕ} (lam : Nat.Partition N) (U : Finset (Σ i : Fin k, X i)) :
    Finset (Finset (CyclicEdge X)) :=
  @Finset.filter _ (fun C ↦ ∃ hC : C ∈ cyclicSubgraphsOn X U, (compSlice U 0).card = N ∧
    @Equiv.Perm.fullCycleType _ _ (Classical.decEq _)
      (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)) = lam.parts)
    (Classical.decPred _) (cyclicSubgraphsOn X U)

theorem cyclicLamSubgraphsOn_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {N : ℕ} (lam : Nat.Partition N) (U : Finset (Σ i : Fin k, X i)) :
    cyclicLamSubgraphsOn X lam U =
      @Finset.filter _ (fun C ↦ ∃ hC : C ∈ cyclicSubgraphsOn X U, (compSlice U 0).card = N ∧
        @Equiv.Perm.fullCycleType _ _ (Classical.decEq _)
          (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)) = lam.parts)
        (Classical.decPred _) (cyclicSubgraphsOn X U) := by rfl

@[simp]
theorem mem_cyclicLamSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    {N : ℕ} (lam : Nat.Partition N) (U : Finset (Σ i : Fin k, X i))
    (C : Finset (CyclicEdge X)) :
    C ∈ cyclicLamSubgraphsOn X lam U ↔
      ∃ hC : C ∈ cyclicSubgraphsOn X U, (compSlice U 0).card = N ∧
        @Equiv.Perm.fullCycleType _ _ (Classical.decEq _)
          (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)) = lam.parts := by
  rw [cyclicLamSubgraphsOn_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem mem_cyclicLamSubgraphsOn_iff {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [DecidableEq (X 0)] {N : ℕ} (lam : Nat.Partition N) (U : Finset (Σ i : Fin k, X i))
    (C : Finset (CyclicEdge X)) :
    C ∈ cyclicLamSubgraphsOn X lam U ↔
      ∃ hC : C ∈ cyclicSubgraphsOn X U, (compSlice U 0).card = N ∧
        (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)).fullCycleType = lam.parts := by
  rw [mem_cyclicLamSubgraphsOn]; refine exists_congr fun _ ↦ and_congr Iff.rfl ?_
  rw [Subsingleton.elim (Classical.decEq (compSlice U 0)) inferInstance]

theorem cyclicLamSubgraphsOn_subset {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {N : ℕ} (lam : Nat.Partition N) (U : Finset (Σ i : Fin k, X i)) :
    cyclicLamSubgraphsOn X lam U ⊆ cyclicSubgraphsOn X U := fun _ hC ↦
  ((mem_cyclicLamSubgraphsOn lam U _).mp hC).1

/-- Family `𝒞_U^{(N)}` of single-cycle subgraphs on `U` with `(compSlice U 0).card = N` and
`0 < N`. -/
noncomputable def cyclicNSubgraphsOn {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (N : ℕ) (U : Finset (Σ i : Fin k, X i)) : Finset (Finset (CyclicEdge X)) :=
  @Finset.filter _ (fun C ↦ 0 < N ∧ ∃ hC : C ∈ cyclicSubgraphsOn X U, (compSlice U 0).card = N ∧
    @Equiv.Perm.fullCycleType _ _ (Classical.decEq _)
      (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)) = {N})
    (Classical.decPred _) (cyclicSubgraphsOn X U)

theorem cyclicNSubgraphsOn_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (N : ℕ) (U : Finset (Σ i : Fin k, X i)) :
    cyclicNSubgraphsOn X N U =
      @Finset.filter _ (fun C ↦ 0 < N ∧ ∃ hC : C ∈ cyclicSubgraphsOn X U,
        (compSlice U 0).card = N ∧ @Equiv.Perm.fullCycleType _ _ (Classical.decEq _)
          (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)) = {N})
        (Classical.decPred _) (cyclicSubgraphsOn X U) := by rfl

@[simp]
theorem mem_cyclicNSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    (N : ℕ) (U : Finset (Σ i : Fin k, X i)) (C : Finset (CyclicEdge X)) :
    C ∈ cyclicNSubgraphsOn X N U ↔
      0 < N ∧ ∃ hC : C ∈ cyclicSubgraphsOn X U, (compSlice U 0).card = N ∧
        @Equiv.Perm.fullCycleType _ _ (Classical.decEq _)
          (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)) = {N} := by
  rw [cyclicNSubgraphsOn_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

theorem mem_cyclicNSubgraphsOn_iff {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [DecidableEq (X 0)] (N : ℕ) (U : Finset (Σ i : Fin k, X i)) (C : Finset (CyclicEdge X)) :
    C ∈ cyclicNSubgraphsOn X N U ↔
      0 < N ∧ ∃ hC : C ∈ cyclicSubgraphsOn X U, (compSlice U 0).card = N ∧
        (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨C, hC⟩)).fullCycleType = {N} := by
  rw [mem_cyclicNSubgraphsOn]
  refine and_congr Iff.rfl (exists_congr fun _ ↦ and_congr Iff.rfl ?_)
  rw [Subsingleton.elim (Classical.decEq (compSlice U 0)) inferInstance]

theorem cyclicNSubgraphsOn_eq_lam {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {N : ℕ} (hN : 0 < N) (U : Finset (Σ i : Fin k, X i)) :
    cyclicNSubgraphsOn X N U = cyclicLamSubgraphsOn X (Nat.Partition.indiscrete N) U := by
  ext C; rw [mem_cyclicNSubgraphsOn, mem_cyclicLamSubgraphsOn, and_iff_right hN,
    Nat.Partition.indiscrete_parts hN.ne']

theorem cyclicNSubgraphsOn_subset {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (N : ℕ) (U : Finset (Σ i : Fin k, X i)) :
    cyclicNSubgraphsOn X N U ⊆ cyclicSubgraphsOn X U := fun _ hC ↦
  ((mem_cyclicNSubgraphsOn N U _).mp hC).2.1

/-- A subgraph `C` of `cyclicDigraph X` is a single directed cycle graph on `U` if it is
functional on `U`, `U` is nonempty, and every vertex in `U` reaches every other vertex in `U`
along `C`. -/
def IsSingleCycleOn {k : ℕ} [NeZero k] (X : Fin k → Type*) (U : Finset (Σ i : Fin k, X i))
    (C : Finset (CyclicEdge X)) : Prop :=
  IsSubgraphFunctionalOn X U C ∧ U.Nonempty ∧
    ∀ u ∈ U, ∀ v ∈ U, (cyclicDigraph X).ReachesIn C u v

theorem isSingleCycleOn_def {k : ℕ} [NeZero k] (X : Fin k → Type*)
    (U : Finset (Σ i : Fin k, X i)) (C : Finset (CyclicEdge X)) :
    IsSingleCycleOn X U C ↔
      IsSubgraphFunctionalOn X U C ∧ U.Nonempty ∧
        ∀ u ∈ U, ∀ v ∈ U, (cyclicDigraph X).ReachesIn C u v := Iff.rfl

private lemma fullCycleType_eq_singleton_iff_forall_sameCycle {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Equiv.Perm α) :
    σ.fullCycleType = {Fintype.card α} ↔ Nonempty α ∧ ∀ x y : α, σ.SameCycle x y := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨x⟩, h⟩ ↦ Equiv.Perm.fullCycleType_of_forall_sameCycle σ (h x)⟩
  classical
  have hc : Multiset.card σ.fullCycleType = 1 := by rw [h, Multiset.card_singleton]
  rw [Equiv.Perm.fullCycleType_eq_map_card_orbit, Multiset.card_map, Finset.card_val] at hc
  refine ⟨by_contra fun h0 ↦ by
      rw [not_nonempty_iff] at h0; simp [Equiv.Perm.fullCycleType_of_isEmpty] at h,
    fun x y ↦ (Equiv.Perm.orbitRel_zpowers_apply σ).mp (Quotient.exact
      (Finset.card_le_one.mp hc.le _ (Finset.mem_univ _) _ (Finset.mem_univ _)))⟩

private lemma sigma_prefixBij_eq_toEndo {k : ℕ} [NeZero k] {S : Fin k → Type*}
    (g : ∀ i : Fin k, S i ≃ S (i + 1)) (m : ℕ) (hm : m < k) (x : S 0) :
    (⟨⟨m, hm⟩, prefixBij (S := S) (fun i ↦ g i.1) m hm x⟩ : Σ j, S j) =
      (toEndo (fun j y ↦ g j y))^[m] ⟨0, x⟩ := by
  induction m with
  | zero => exact sigma_cast_type (Fin.ext rfl) x
  | succ m ih => exact (sigma_cast_type (Fin.ext (by
      simp [Fin.add_def, Nat.mod_eq_of_lt hm]) : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) + 1 =
        ⟨m + 1, hm⟩) _).trans (by rw [Function.iterate_succ_apply', ← ih _, toEndo_apply])

private lemma compFirstOfBijs_eq_compFirst {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1))
    (x : compSlice U 0) : compFirstOfBijs g x = compFirst (fun j y ↦ g j y) x := by
  have hk : k - 1 < k := Nat.sub_lt (NeZero.pos k) Nat.one_pos
  have h1 : (⟨0, compFirstOfBijs g x⟩ : Σ j, ↥(compSlice U j)) = toEndo (fun j y ↦ g j y)
      ⟨⟨k - 1, hk⟩, prefixBij (S := fun j ↦ ↥(compSlice U j)) (fun i ↦ g i.1) (k - 1) hk x⟩ := by
    rw [toEndo_apply]; exact sigma_cast_type (fin_last_add_one k) _
  rw [sigma_prefixBij_eq_toEndo g (k - 1) hk x, ← Function.iterate_succ_apply'
    (toEndo (fun j y ↦ g j y)) (k - 1) ⟨0, x⟩, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (NeZero.pos k), ← sigma_compFirst] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

private lemma compFirstOfBijs_pow_apply {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1))
    (m : ℕ) (x : compSlice U 0) :
    (compFirstOfBijs g ^ m) x = (compFirst (fun j y ↦ g j y))^[m] x :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih,
      compFirstOfBijs_eq_compFirst]) m

private lemma reachesIn_toEndo_of_bijs {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hC : IsSubgraphFunctionalOn X U C) (g : ∀ i : Fin k, compSlice U i ≃ compSlice U (i + 1))
    (hg : ∀ i x, (g i x).1 = (inducedSliceMap hC i x).1)
    (m : ℕ) (p : Σ j : Fin k, compSlice U j) :
    (cyclicDigraph X).ReachesIn C ⟨p.1, p.2.1⟩
      ⟨((toEndo (fun j y ↦ g j y))^[m] p).1, ((toEndo (fun j y ↦ g j y))^[m] p).2.1⟩ :=
  Nat.rec (.refl _ _ _) (fun m ih ↦ by
    set q := (toEndo (fun j y ↦ g j y))^[m] p
    have hs := DirectedMultigraph.ReachesIn.single (G := cyclicDigraph X)
      (show (⟨q.1, q.2.1, (g q.1 q.2).1⟩ : CyclicEdge X) ∈ C from
        hg q.1 q.2 ▸ inducedSliceMap_spec hC q.1 q.2)
    rw [cyclicDigraph_src, cyclicDigraph_tgt] at hs
    rw [Function.iterate_succ_apply', toEndo_apply]; exact ih.trans hs) m

/-- **Cycle bijection lemma**: a functional subgraph `C` on `U` is a single cycle graph on `U`
if and only if each induced component map `inducedSliceMap hC i : compSlice U i →
compSlice U (i + 1)` is a bijection and `compFirstOfBijs` has full cycle type
`{(compSlice U 0).card}` (single cycle). -/
theorem isSingleCycle_iff_bij_and_nCycle {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hC : IsSubgraphFunctionalOn X U C) :
    IsSingleCycleOn X U C ↔
      ∃ hbij : ∀ i : Fin k, Function.Bijective (inducedSliceMap hC i),
        @Equiv.Perm.fullCycleType _ _ (Classical.decEq _)
          (compFirstOfBijs fun i ↦ Equiv.ofBijective (inducedSliceMap hC i) (hbij i)) =
          {(compSlice U 0).card} := by classical
  constructor
  · rintro ⟨_, hUne, hreach⟩; have hC' := (isSubgraphFunctionalOn_def X U C).mp hC
    have hsurj (i : Fin k) : Function.Surjective (inducedSliceMap hC i) := fun y ↦ by
      have hyU := (mem_compSlice U (i + 1) y.1).mp y.2; obtain ⟨e₀, ⟨he₀, hs₀⟩, -⟩ := hC'.2 _ hyU
      obtain ⟨_, -, ⟨e, heC, -, ht⟩⟩ := Relation.TransGen.tail'_iff.mp
        (Relation.TransGen.head'_iff.mpr ⟨_, ⟨e₀, he₀, hs₀, rfl⟩,
          (DirectedMultigraph.reachesIn_def _ _ _ _).mp (hreach _ (hC'.1 e₀ he₀).2 _ hyU)⟩)
      have he1 : e.1 = i := add_right_cancel (b := (1 : Fin k))
        (by simpa [cyclicDigraph_tgt] using congrArg Sigma.fst ht)
      have hsrc := (hC'.1 e heC).1; rw [cyclicDigraph_src] at hsrc; rw [cyclicDigraph_tgt] at ht
      rcases e with ⟨j, u, v⟩; dsimp only at he1; subst he1
      obtain rfl : v = y.1 := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
      exact ⟨⟨u, (mem_compSlice U j u).mpr hsrc⟩,
        (inducedSliceMap_eq_iff hC ⟨u, (mem_compSlice U j u).mpr hsrc⟩ y).mpr heC⟩
    have hbij (i : Fin k) : Function.Bijective (inducedSliceMap hC i) := by
      have hge j : (compSlice U (j + 1)).card ≤ (compSlice U j).card := by
        simpa [Fintype.card_coe] using Fintype.card_le_of_surjective _ (hsurj j)
      have h1 (j : Fin k) : (-(j + 1) + 1 : Fin k) = -j := by abel
      have hc := fin_cycle_le (fun j ↦ (compSlice U (-j)).card)
        (fun j ↦ h1 j ▸ hge (-(j + 1))) (-(i + 1))
      rw [h1 i, neg_neg, neg_neg] at hc
      exact (Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨hsurj i, by simp [Fintype.card_coe, le_antisymm hc (hge i)]⟩
    refine ⟨hbij, ?_⟩; let g' := fun i ↦ Equiv.ofBijective (inducedSliceMap hC i) (hbij i)
    have hreach_endo {a b : Σ i : Fin k, X i} (hr : (cyclicDigraph X).ReachesIn C a b)
        (ha : a ∈ U) : ∃ n : ℕ, b = ⟨((toEndo (fun j y ↦ g' j y))^[n]
          ⟨a.1, ⟨a.2, (mem_compSlice U a.1 a.2).mpr ha⟩⟩).1, ((toEndo (fun j y ↦ g' j y))^[n]
          ⟨a.1, ⟨a.2, (mem_compSlice U a.1 a.2).mpr ha⟩⟩).2.1⟩ := by
      rw [DirectedMultigraph.reachesIn_def] at hr; induction hr with
      | refl => exact ⟨0, rfl⟩
      | @tail _ _ _ hcd ih =>
        obtain ⟨n, rfl⟩ := ih; rcases hcd with ⟨e, heC, hsc, htd⟩
        set q := (toEndo (fun j y ↦ g' j y))^[n]
          ⟨a.1, ⟨a.2, (mem_compSlice U a.1 a.2).mpr ha⟩⟩
        have heq := (hC'.2 _ ((mem_compSlice U q.1 q.2.1).mp q.2.2)).unique ⟨heC, hsc⟩
          ⟨inducedSliceMap_spec hC q.1 q.2, cyclicDigraph_src X _⟩
        subst heq; rw [cyclicDigraph_tgt] at htd
        exact ⟨n + 1, by rw [Function.iterate_succ_apply', toEndo_apply]; exact htd.symm⟩
    have hsame (x y : compSlice U 0) : (compFirstOfBijs g').SameCycle x y := by
      obtain ⟨n, heq⟩ := hreach_endo
        (hreach ⟨0, x.1⟩ ((mem_compSlice U 0 x.1).mp x.2) ⟨0, y.1⟩
          ((mem_compSlice U 0 y.1).mp y.2)) ((mem_compSlice U 0 x.1).mp x.2)
      have hfst := (congrArg Sigma.fst heq).symm
      rw [toEndo_iterate_fst, zero_add, Fin.ext_iff] at hfst
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero (by simpa using hfst)
      rw [← sigma_iterate_compFirst (fun j z ↦ g' j z) m x, ← compFirstOfBijs_pow_apply] at heq
      exact ⟨m, Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2).symm⟩
    obtain ⟨⟨i, u⟩, hu⟩ := hUne
    have h0ne : Nonempty (compSlice U 0) := Finset.Nonempty.coe_sort (Finset.card_pos.mp <| by
      rw [← (isNChoiceSet_def _ _).mp (compSlice_card_const_of_bijs g') i]
      exact Finset.card_pos.mpr ⟨u, (mem_compSlice U i u).mpr hu⟩)
    rw [Subsingleton.elim (Classical.decEq (compSlice U 0)) inferInstance]
    simpa [Fintype.card_coe] using
      (fullCycleType_eq_singleton_iff_forall_sameCycle (compFirstOfBijs g')).mpr ⟨h0ne, hsame⟩
  · rintro ⟨hbij, hft⟩; let g' := fun i ↦ Equiv.ofBijective (inducedSliceMap hC i) (hbij i)
    rw [Subsingleton.elim (Classical.decEq (compSlice U 0)) inferInstance] at hft
    obtain ⟨⟨x₀⟩, hsame⟩ := (fullCycleType_eq_singleton_iff_forall_sameCycle
      (compFirstOfBijs g')).mp (by simpa [Fintype.card_coe] using hft)
    refine ⟨hC, ⟨⟨0, x₀.1⟩, (mem_compSlice U 0 x₀.1).mp x₀.2⟩, fun ⟨i, x⟩ hx ⟨j, y⟩ hy ↦ ?_⟩
    have hx' := (mem_compSlice U i x).mpr hx; have hy' := (mem_compSlice U j y).mpr hy
    let q₁ := (toEndo (fun l z ↦ g' l z))^[k - i.1] ⟨i, ⟨x, hx'⟩⟩
    have hq₁ : q₁.1 = 0 := by
      rw [toEndo_iterate_fst, Fin.ext_iff, Fin.val_zero]
      exact (Nat.add_mod_mod _ _ _).trans (by rw [Nat.add_sub_cancel' i.2.le, Nat.mod_self])
    let x₁ : compSlice U 0 := Equiv.cast (congrArg (fun l ↦ compSlice U l) hq₁) q₁.2
    let pb := prefixBij (S := fun l ↦ ↥(compSlice U l)) (fun l ↦ g' l.1) j.1 j.2
    let y₁ : compSlice U 0 := pb.symm ⟨y, hy'⟩
    obtain ⟨m, hm⟩ := (hsame x₁ y₁).exists_nat_pow_eq
    have hr1 : (cyclicDigraph X).ReachesIn C ⟨i, x⟩ ⟨0, x₁.1⟩ := (sigma_cast_slice hq₁ q₁.2) ▸
      reachesIn_toEndo_of_bijs hC g' (fun _ _ ↦ rfl) (k - i.1) ⟨i, ⟨x, hx'⟩⟩
    have hr2 : (cyclicDigraph X).ReachesIn C ⟨0, x₁.1⟩ ⟨0, y₁.1⟩ := by
      have hr := reachesIn_toEndo_of_bijs hC g' (fun _ _ ↦ rfl) (k * m) ⟨0, x₁⟩
      rwa [← sigma_iterate_compFirst (fun l z ↦ g' l z) m x₁,
        ← compFirstOfBijs_pow_apply, hm] at hr
    have hr3 : (cyclicDigraph X).ReachesIn C ⟨0, y₁.1⟩ ⟨j, y⟩ := by
      have hr := reachesIn_toEndo_of_bijs hC g' (fun _ _ ↦ rfl) j.1 ⟨0, y₁⟩
      have hs := sigma_prefixBij_eq_toEndo g' j.1 j.2 y₁
      rw [show prefixBij (S := fun l ↦ ↥(compSlice U l)) (fun l ↦ g' l.1) j.1 j.2 y₁ =
        ⟨y, hy'⟩ from pb.apply_symm_apply ⟨y, hy'⟩] at hs; rwa [← hs] at hr
    exact (hr1.trans hr2).trans hr3

/-- Every single-cycle subgraph `C` on `U` implies `U` is an $N$-choice set with
`N = (compSlice U 0).card > 0`. -/
theorem isNChoiceSet_of_isSingleCycleOn {k : ℕ} [NeZero k] {X : Fin k → Type*}
    {U : Finset (Σ i : Fin k, X i)} {C : Finset (CyclicEdge X)}
    (hC : IsSingleCycleOn X U C) :
    0 < (compSlice U 0).card ∧ IsNChoiceSet (compSlice U 0).card U := by
  obtain ⟨hbij, _⟩ := (isSingleCycle_iff_bij_and_nCycle hC.1).mp hC
  have hN :=
    compSlice_card_const_of_bijs fun i ↦ Equiv.ofBijective (inducedSliceMap hC.1 i) (hbij i)
  obtain ⟨⟨i, x⟩, hx⟩ := hC.2.1; refine ⟨?_, hN⟩
  rw [← (isNChoiceSet_def _ _).mp hN i]
  exact Finset.card_pos.mpr ⟨x, (mem_compSlice U i x).mpr hx⟩

/-- Characterization of `IsSingleCycleOn X U C` as membership in `cyclicNSubgraphsOn`. -/
theorem isSingleCycleOn_iff_mem_cyclicNSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] (U : Finset (Σ i : Fin k, X i)) (C : Finset (CyclicEdge X)) :
    IsSingleCycleOn X U C ↔ C ∈ cyclicNSubgraphsOn X (compSlice U 0).card U := by
  constructor
  · intro hSC; obtain ⟨hpos, -⟩ := isNChoiceSet_of_isSingleCycleOn hSC
    obtain ⟨hbij, hft⟩ := (isSingleCycle_iff_bij_and_nCycle hSC.1).mp hSC
    have hSC' := (isSubgraphFunctionalOn_def X U C).mp hSC.1
    have hmem : C ∈ cyclicSubgraphsOn X U := (mem_cyclicSubgraphsOn U C).mpr ⟨hSC.1,
      Finset.ext fun u ↦ by
        rw [mem_cyclicVertices]; refine ⟨fun hcyc ↦ ?_, fun hu ↦ ?_⟩
        · obtain ⟨_, ⟨e, heC, hs, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hcyc
          exact hs ▸ (hSC'.1 e heC).1
        · obtain ⟨e, ⟨heC, hs⟩, -⟩ := hSC'.2 u hu
          exact Relation.TransGen.head'_iff.mpr ⟨_, ⟨e, heC, hs, rfl⟩,
            (DirectedMultigraph.reachesIn_def _ _ _ _).mp (hSC.2.2 _ (hSC'.1 e heC).2 u hu)⟩⟩
    rw [mem_cyclicNSubgraphsOn]; refine ⟨hpos, hmem, rfl, ?_⟩
    rwa [show cyclicSubgraphEquivPiBij U ⟨C, hmem⟩ =
      fun i ↦ Equiv.ofBijective (inducedSliceMap hSC.1 i) (hbij i) from by ext i x; rfl]
  · intro hC; obtain ⟨_, hmem, -, hft⟩ := (mem_cyclicNSubgraphsOn _ U C).mp hC
    rw [isSingleCycle_iff_bij_and_nCycle ((mem_cyclicSubgraphsOn U C).mp hmem).1]
    exact ⟨fun i ↦ inducedSliceMap_bijective_of_mem hmem i, hft⟩

end CycleBijection

section CycleEnumeration

private lemma partition_filter_not_two_le {N : ℕ} (lam : Nat.Partition N) :
    lam.parts.filter (fun a ↦ ¬ 2 ≤ a) = Multiset.replicate (lam.parts.count 1) 1 := by
  ext x; rcases eq_or_ne x 1 with rfl | hx1; · simp
  rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx1]
  by_cases hx2 : 2 ≤ x
  · exact Multiset.count_filter_of_neg (by omega)
  · exact Multiset.count_eq_zero.mpr fun hx ↦ by
      have := lam.parts_pos (Multiset.mem_filter.mp hx).1; omega

private lemma partition_sum_filter_add_count_one {N : ℕ} (lam : Nat.Partition N) :
    (lam.parts.filter (2 ≤ ·)).sum + lam.parts.count 1 = N := by
  have h := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) lam.parts)
  rwa [partition_filter_not_two_le, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    mul_one, lam.parts_sum] at h

private lemma fullCycleType_eq_parts_iff_cycleType_eq_filter {α : Type*} [Fintype α]
    [DecidableEq α] {N : ℕ} (lam : Nat.Partition N) (hα : Fintype.card α = N)
    (σ : Equiv.Perm α) :
    σ.fullCycleType = lam.parts ↔ σ.cycleType = lam.parts.filter (2 ≤ ·) := by
  refine ⟨fun h ↦ by rw [← h, Equiv.Perm.filter_fullCycleType_eq_cycleType], fun h ↦ ?_⟩
  have hcnt : lam.parts.count 1 = N - (lam.parts.filter (2 ≤ ·)).sum := by
    have := partition_sum_filter_add_count_one lam; omega
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, h, hα, ← Equiv.Perm.sum_cycleType,
    h, ← hcnt, ← partition_filter_not_two_le lam, Multiset.filter_add_not]

/-- Number of cyclic subgraphs `C ∈ cyclicSubgraphsOn X U` on any $N$-choice set `U` equals
`(N !)^k`. -/
theorem card_cyclicSubgraphsOn_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {N : ℕ} {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet N U) :
    (cyclicSubgraphsOn X U).card = (N !)^k := by classical
  have he (i : Fin k) : ↥(compSlice U i) ≃ Fin N :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((isNChoiceSet_def N U).mp hU i))
  rw [← Fintype.card_coe, Fintype.card_congr (cyclicSubgraphEquivPiBij U), Fintype.card_pi,
    Finset.prod_congr rfl fun i _ ↦ by
      rw [Fintype.card_congr (Equiv.equivCongr (he i) (he (i + 1))), Fintype.card_perm,
        Fintype.card_fin], Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **$\lambda$-cyclic enumeration lemma**: for every $N$-choice set `U` and partition
`lam : Nat.Partition N`,
`|(cyclicLamSubgraphsOn X lam U)| * ∏ l=1..N l^{m_l} m_l! = (N !)^k`. -/
theorem card_cyclicLamSubgraphsOn_mul_eq {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {N : ℕ} (lam : Nat.Partition N) {U : Finset (Σ i : Fin k, X i)}
    (hU : IsNChoiceSet N U) :
    (cyclicLamSubgraphsOn X lam U).card *
        (∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)!) = (N !)^k := by
  classical
  let m := lam.parts.filter (2 ≤ ·)
  let P : Finset (Equiv.Perm (compSlice U 0)) := Finset.univ.filter fun σ ↦ σ.cycleType = m
  have hN0 : Fintype.card (compSlice U 0) = N :=
    (Fintype.card_coe _).trans ((isNChoiceSet_def N U).mp hU 0)
  let e₁₂ := (cyclicSubgraphEquivPiBij U).trans (rightCompBijEquiv U)
  let E : ↥(cyclicLamSubgraphsOn X lam U) ≃
      (∀ i : {i : Fin k // i.1 + 1 < k}, compSlice U i.1 ≃ compSlice U (i.1 + 1)) × ↥P :=
    { toFun := fun C ↦ let p := e₁₂ ⟨C.1, ((mem_cyclicLamSubgraphsOn lam U C.1).mp C.2).1⟩
        (p.1, ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (fullCycleType_eq_parts_iff_cycleType_eq_filter lam hN0 p.2).mp
            (by convert ((mem_cyclicLamSubgraphsOn lam U C.1).mp C.2).2.2; rfl)⟩⟩)
      invFun := fun ⟨h, σ⟩ ↦ let C := e₁₂.symm (h, σ.1)
        ⟨C.1, (mem_cyclicLamSubgraphsOn lam U C.1).mpr ⟨C.2, Fintype.card_coe _ ▸ hN0, by
          have hc : compFirstOfBijs (cyclicSubgraphEquivPiBij U C) = σ.1 :=
            congrArg Prod.snd (e₁₂.apply_symm_apply (h, σ.1))
          convert (fullCycleType_eq_parts_iff_cycleType_eq_filter lam hN0 σ.1).mpr
            (Finset.mem_filter.mp σ.2).2⟩⟩
      left_inv := fun C ↦ Subtype.ext <| by
        dsimp; exact congrArg Subtype.val
          (e₁₂.symm_apply_apply ⟨C.1, ((mem_cyclicLamSubgraphsOn lam U C.1).mp C.2).1⟩)
      right_inv := fun ⟨h, σ⟩ ↦ Prod.ext
        (by dsimp; exact congrArg Prod.fst (e₁₂.apply_symm_apply (h, σ.1)))
        (Subtype.ext <| by dsimp; exact congrArg Prod.snd (e₁₂.apply_symm_apply (h, σ.1))) }
  have he (i : Fin k) : ↥(compSlice U i) ≃ Fin N :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((isNChoiceSet_def N U).mp hU i))
  have hpi : Fintype.card (∀ i : {i : Fin k // i.1 + 1 < k},
      compSlice U i.1 ≃ compSlice U (i.1 + 1)) = (N !)^(k - 1) := by
    rw [Fintype.card_pi, Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_congr
        (Equiv.equivCongr (he i.1) (he (i.1 + 1))), Fintype.card_perm, Fintype.card_fin],
      Finset.prod_const, Finset.card_univ, Fintype.card_congr ⟨fun i ↦ (⟨i.1.1, by omega⟩ :
        Fin (k - 1)), fun j ↦ ⟨⟨j.1, by omega⟩, by dsimp; omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Fintype.card_fin]
  have hpart := partition_sum_filter_add_count_one lam
  have hmcond : m.sum ≤ Fintype.card (compSlice U 0) ∧ ∀ a ∈ m, 2 ≤ a := by
    rw [hN0]; exact ⟨by dsimp [m]; omega, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
  have hprod : (∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)!) =
      (N - m.sum)! * m.prod * ∏ n ∈ m.toFinset, (m.count n)! := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [m, show m = 0 from Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
        have := (Multiset.le_sum_of_mem (Multiset.mem_filter.mp ha).1).trans_eq lam.parts_sum
        have := (Multiset.mem_filter.mp ha).2; omega]
    · have hsub : m.toFinset ⊆ Finset.Icc 2 N := fun n hn ↦
        let ⟨h1, h2⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hn)
        Finset.mem_Icc.mpr ⟨h2, (Multiset.le_sum_of_mem h1).trans_eq lam.parts_sum⟩
      rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) from Finset.ext fun l ↦ by
          simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp),
        one_pow, one_mul, show lam.parts.count 1 = N - m.sum from by dsimp [m]; omega,
        Finset.prod_congr rfl fun l hl ↦ by
          rw [← Multiset.count_filter_of_pos (Finset.mem_Icc.mp hl).1], Finset.prod_mul_distrib,
        (Finset.prod_subset hsub fun l _ hl ↦ by
          rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hl), pow_zero]).symm.trans
          (Finset.prod_multiset_count m).symm, (Finset.prod_subset hsub fun l _ hl ↦ by
          rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hl),
            Nat.factorial_zero]).symm, mul_assoc]
  have hperm := Equiv.Perm.card_of_cycleType_mul_eq (compSlice U 0) m
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmcond h), hN0] at hperm
  rw [hprod, ← Fintype.card_coe, Fintype.card_congr E, Fintype.card_prod, hpi, Fintype.card_coe,
    mul_assoc, show P.card * ((N - m.sum)! * m.prod * ∏ n ∈ m.toFinset, (m.count n)!) = N ! from
      by simpa [P] using hperm, ← pow_succ, Nat.sub_add_cancel (NeZero.pos k)]

/-- **Single-cycle enumeration product**: for `0 < N` and any $N$-choice set `U`,
`|(cyclicNSubgraphsOn X N U)| * N = (N !)^k`. -/
theorem card_cyclicNSubgraphsOn_mul_eq {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {N : ℕ} (hN : 0 < N) {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet N U) :
    (cyclicNSubgraphsOn X N U).card * N = (N !)^k := by
  rw [cyclicNSubgraphsOn_eq_lam X hN U]
  have hprod : (∏ l ∈ Finset.Icc 1 N, l ^ ((Nat.Partition.indiscrete N).parts.count l) *
      ((Nat.Partition.indiscrete N).parts.count l)!) = N := by
    rw [Nat.Partition.indiscrete_parts hN.ne', Finset.prod_eq_single N (fun l _ hl ↦ by simp [hl])
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) hmem)]; simp
  simpa [hprod] using card_cyclicLamSubgraphsOn_mul_eq X (Nat.Partition.indiscrete N) hU

/-- **Cycle enumeration lemma**: for `0 < N` and any $N$-choice set `U`,
`|(cyclicNSubgraphsOn X N U)| = (N !)^(k - 1) * (N - 1)!`. -/
theorem card_cyclicNSubgraphsOn {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {N : ℕ} (hN : 0 < N) {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet N U) :
    (cyclicNSubgraphsOn X N U).card = (N !)^(k - 1) * (N - 1)! := by
  apply Nat.eq_of_mul_eq_mul_right hN
  rw [card_cyclicNSubgraphsOn_mul_eq X hN hU, mul_assoc, mul_comm ((N - 1)!) N,
    Nat.mul_factorial_pred hN.ne', ← pow_succ, Nat.sub_add_cancel (NeZero.pos k)]

/-- On any $1$-choice set `U`, `|(cyclicNSubgraphsOn X 1 U)| = 1`. -/
theorem card_cyclicNSubgraphsOn_one {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet 1 U) :
    (cyclicNSubgraphsOn X 1 U).card = 1 := by simpa using card_cyclicNSubgraphsOn X Nat.one_pos hU

end CycleEnumeration

section EventuallyCyclicPartitions

private lemma image_iterate_stabilizes {α : Type*} [Fintype α] [DecidableEq α] (φ : α → α) :
    ∀ r ≥ Fintype.card α, Finset.univ.image (φ^[r]) = Finset.univ.image (φ^[Fintype.card α]) :=
  fun r hr ↦ by
    let I n : Finset α := Finset.univ.image (φ^[n])
    have hstep n : I (n + 1) = (I n).image φ := by
      dsimp [I]; rw [Finset.image_image]; congr 1; exact Function.iterate_succ' φ n
    have hsub n : I (n + 1) ⊆ I n := Finset.image_subset_iff.mpr fun z _ ↦
      Finset.mem_image.mpr ⟨φ z, Finset.mem_univ _, (Function.iterate_succ_apply φ n z).symm⟩
    have hstab m d (hm : I (m + 1) = I m) : I (m + d) = I m := by
      induction d with | zero => rfl | succ d ih => rw [← add_assoc, hstep, ih, ← hstep, hm]
    obtain ⟨m, hm, hmeq⟩ : ∃ m ≤ Fintype.card α, I (m + 1) = I m := by
      by_contra h; push Not at h
      have hdrop m (hm : m ≤ Fintype.card α + 1) : (I m).card + m ≤ Fintype.card α := by
        induction m with | zero => simp [I] | succ m ih =>
          have := Finset.card_lt_card (lt_of_le_of_ne (hsub m) (h m (by omega)))
          have := ih (by omega); omega
      have := hdrop (Fintype.card α + 1) le_rfl; omega
    change I r = I (Fintype.card α)
    rw [← Nat.add_sub_cancel' (hm.trans hr), hstab _ _ hmeq,
      ← Nat.add_sub_cancel' hm, hstab _ _ hmeq]

private lemma mem_stabilized_image_iff_periodic {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → α) (x : α) :
    x ∈ Finset.univ.image (φ^[Fintype.card α]) ↔ ∃ m > 0, φ^[m] x = x := by
  let U₀ : Finset α := Finset.univ.image (φ^[Fintype.card α]); constructor
  · intro hx
    have himg : U₀.image φ = U₀ := by
      dsimp [U₀]; rw [Finset.image_image, ← Function.iterate_succ']
      exact image_iterate_stabilizes φ _ (Nat.le_succ _)
    let φ₀ (y : U₀) : U₀ :=
      ⟨φ y.1, (Finset.ext_iff.mp himg (φ y.1)).mp (Finset.mem_image_of_mem φ y.2)⟩
    let σ := Equiv.ofBijective φ₀ ((Fintype.bijective_iff_surjective_and_card φ₀).mpr
      ⟨fun ⟨y, hy⟩ ↦ let ⟨z, hz, hzy⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
        ⟨⟨z, hz⟩, Subtype.ext hzy⟩, rfl⟩)
    have hpow n (y : U₀) : ((σ ^ n) y).1 = φ^[n] y.1 := Nat.rec rfl (fun n ih ↦ by
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]; rfl) n
    exact ⟨orderOf σ, orderOf_pos σ,
      by simpa [pow_orderOf_eq_one σ] using (hpow (orderOf σ) ⟨x, hx⟩).symm⟩
  · rintro ⟨m, hm, hfix⟩
    rw [← image_iterate_stabilizes φ _ (Nat.le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_left _ hm)), Finset.mem_image]
    exact ⟨x, Finset.mem_univ _,
      by rw [Function.iterate_mul]; exact Function.IsFixedPt.iterate hfix _⟩

private lemma compFirstOfBijs_cyclicPart_apply {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : CyclicTuple X)
    (x : compSlice (cyclicVertices X (tupleEdges f)) 0) :
    (compFirstOfBijs (cyclicSubgraphEquivPiBij (cyclicVertices X (tupleEdges f))
      ⟨cyclicPart X (tupleEdges f), functional_cyclicPart_mem f⟩) x).1 = compFirst f x.1 := by
  let U := cyclicVertices X (tupleEdges f)
  let C : cyclicSubgraphsOn X U := ⟨cyclicPart X (tupleEdges f), functional_cyclicPart_mem f⟩
  let g := cyclicSubgraphEquivPiBij U C
  have hg i (y : compSlice U i) : (g i y).1 = f i y.1 := (mem_tupleEdges f _).mp
    ((mem_cyclicPart (tupleEdges f) _).mp (cyclicSubgraphEquivPiBij_edge_mem U C i y)).1
  have hiter n (p : Σ j : Fin k, ↥(compSlice U j)) : (⟨((toEndo (fun j z ↦ g j z))^[n] p).1,
      ((toEndo (fun j z ↦ g j z))^[n] p).2.1⟩ : Σ j, X j) = (toEndo f)^[n] ⟨p.1, p.2.1⟩ :=
    Nat.rec rfl (fun n ih ↦ by
      rw [Function.iterate_succ_apply', toEndo_apply, Function.iterate_succ_apply', ← ih,
        toEndo_apply, hg]) n
  have h1 := hiter k ⟨0, x⟩; rw [← sigma_compFirst (fun j z ↦ g j z) x,
    ← compFirstOfBijs_eq_compFirst, ← sigma_compFirst f x.1] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

/-- Characterization of `IsEventuallyLamCyclic lam f` in terms of `nChoiceSets X N`,
`functionalWithCyclicOn X U`, and `cyclicLamSubgraphsOn X lam U`. -/
theorem isEventuallyLamCyclic_iff_cyclicPart {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N)
    (f : CyclicTuple X) :
    IsEventuallyLamCyclic lam f ↔
      ∃ U ∈ nChoiceSets X N,
        f ∈ functionalWithCyclicOn X U ∧
          cyclicPart X (tupleEdges f) ∈ cyclicLamSubgraphsOn X lam U := by classical
  set U := cyclicVertices X (tupleEdges f)
  have hU0 : compSlice U 0 = Finset.univ.image ((compFirst f)^[Fintype.card (X 0)]) := by
    ext x; rw [mem_compSlice, mem_cyclicVertices, mem_stabilized_image_iff_periodic]; constructor
    · intro h
      have hto {a b} (hab : Relation.TransGen (fun u v ↦ ∃ e ∈ tupleEdges f,
          (cyclicDigraph X).src e = u ∧ (cyclicDigraph X).tgt e = v) a b) :
          ∃ n > 0, (toEndo f)^[n] a = b := by
        induction hab with
        | @single _ h => rcases h with ⟨e, he, hs, ht⟩; exact ⟨1, Nat.one_pos, by
            rw [← hs, ← ht, cyclicDigraph_src, cyclicDigraph_tgt, Function.iterate_one,
              toEndo_apply, (mem_tupleEdges f e).mp he]⟩
        | @tail _ _ _ h ih =>
          obtain ⟨n, -, rfl⟩ := ih; rcases h with ⟨e, he, hs, ht⟩
          exact ⟨n + 1, Nat.succ_pos n, by
            rw [Function.iterate_succ_apply', ← hs, ← ht, cyclicDigraph_src, cyclicDigraph_tgt,
              toEndo_apply, (mem_tupleEdges f e).mp he]⟩
      obtain ⟨n, hn, hn_eq⟩ := hto h; have hfst := congrArg Sigma.fst hn_eq
      rw [toEndo_iterate_fst, zero_add, Fin.ext_iff] at hfst
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero (by simpa using hfst)
      rw [← sigma_iterate_compFirst] at hn_eq
      exact ⟨m, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn,
        eq_of_heq (Sigma.mk.inj_iff.mp hn_eq).2⟩
    · rintro ⟨m, hm, hm_eq⟩
      have h1 z : ∃ e ∈ tupleEdges f, (cyclicDigraph X).src e = z ∧
          (cyclicDigraph X).tgt e = toEndo f z := ⟨⟨z.1, z.2, f z.1 z.2⟩,
        (mem_tupleEdges f _).mpr rfl, cyclicDigraph_src X _,
        (cyclicDigraph_tgt X _).trans (toEndo_apply f z.1 z.2).symm⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (NeZero.pos k) hm).ne'
      nth_rw 2 [← hm_eq]; rw [sigma_iterate_compFirst, hn]
      exact Nat.rec (.single (h1 _)) (fun _ ih ↦ by
        rw [Function.iterate_succ_apply']; exact ih.tail (h1 _)) n
  have hCmem := functional_cyclicPart_mem f; constructor
  · intro h; obtain ⟨U₀, hU₀card, m, hm, σ, hσf, hσft⟩ := (isEventuallyLamCyclic_def lam f).mp h
    have hUeq : compSlice U 0 = U₀ := by
      rw [hU0, ← image_iterate_stabilizes (compFirst f) (max m (Fintype.card (X 0)))
        (le_max_right _ _), hm (max m (Fintype.card (X 0))) (le_max_left _ _)]
    have hUcard : (compSlice U 0).card = N := hUeq ▸ hU₀card
    refine ⟨U, (mem_nChoiceSets N U).mpr (hUcard ▸ isNChoiceSet_of_nonempty_cyclicSubgraphsOn
      hCmem), (mem_functionalWithCyclicOn U f).mpr rfl,
      (mem_cyclicLamSubgraphsOn_iff lam U _).mpr ⟨hCmem, hUcard, ?_⟩⟩
    let e : ↥(compSlice U 0) ≃ ↥U₀ :=
      Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by rw [hUeq]; rfl
    have hconj : e.permCongr (compFirstOfBijs (cyclicSubgraphEquivPiBij U ⟨_, hCmem⟩)) = σ :=
      Equiv.ext fun y ↦ Subtype.ext <|
        (compFirstOfBijs_cyclicPart_apply f (e.symm y)).trans (hσf y).symm
    rw [← Equiv.Perm.fullCycleType_permCongr e, hconj, hσft]
  · rintro ⟨U', -, hfU', hC⟩; obtain rfl : U = U' := (mem_functionalWithCyclicOn U' f).mp hfU'
    obtain ⟨hC', hcard, hft⟩ := (mem_cyclicLamSubgraphsOn_iff lam U _).mp hC
    exact (isEventuallyLamCyclic_def lam f).mpr ⟨compSlice U 0, hcard, Fintype.card (X 0),
      fun r hr ↦ hU0.symm ▸ image_iterate_stabilizes (compFirst f) r hr,
      _, compFirstOfBijs_cyclicPart_apply f, hft⟩

/-- Characterization of `IsEventuallyNCyclic N f` in terms of `nChoiceSets X N`,
`functionalWithCyclicOn X U`, and `cyclicNSubgraphsOn X N U`. -/
theorem isEventuallyNCyclic_iff_cyclicPart {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ) (f : CyclicTuple X) :
    IsEventuallyNCyclic N f ↔
      0 < N ∧ ∃ U ∈ nChoiceSets X N,
        f ∈ functionalWithCyclicOn X U ∧
          cyclicPart X (tupleEdges f) ∈ cyclicNSubgraphsOn X N U := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [isEventuallyNCyclic_def]
  rw [isEventuallyNCyclic_iff_lam hN, isEventuallyLamCyclic_iff_cyclicPart, and_iff_right hN]
  exact exists_congr fun U ↦
    and_congr Iff.rfl (and_congr Iff.rfl (by rw [cyclicNSubgraphsOn_eq_lam X hN U]))

private lemma pairwiseDisjoint_functionalWithCyclicOn {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (P : Finset (Σ i : Fin k, X i) → CyclicTuple X → Prop) [∀ U, DecidablePred (P U)]
    (S : Finset (Finset (Σ i : Fin k, X i))) :
    (S : Set (Finset (Σ i : Fin k, X i))).PairwiseDisjoint
      (fun U ↦ (functionalWithCyclicOn X U).filter (P U)) := fun U₁ _ U₂ _ hne ↦
  Finset.disjoint_left.mpr fun f h₁ h₂ ↦ hne
    (((mem_functionalWithCyclicOn U₁ f).mp (Finset.mem_filter.mp h₁).1).symm.trans
      ((mem_functionalWithCyclicOn U₂ f).mp (Finset.mem_filter.mp h₂).1))

/-- Disjoint partition of `eventuallyLamCyclicSet X lam` over $N$-choice sets `U`. -/
theorem eventuallyLamCyclicSet_eq_biUnion {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    eventuallyLamCyclicSet X lam =
      (nChoiceSets X N).biUnion fun U ↦
        (functionalWithCyclicOn X U).filter
          (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicLamSubgraphsOn X lam U) := by
  ext f; simp [isEventuallyLamCyclic_iff_cyclicPart]

/-- Disjoint partition of `eventuallyNCyclicSet X N` over $N$-choice sets `U`. -/
theorem eventuallyNCyclicSet_eq_biUnion {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ) :
    eventuallyNCyclicSet X N =
      (nChoiceSets X N).biUnion fun U ↦
        (functionalWithCyclicOn X U).filter
          (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicNSubgraphsOn X N U) := by
  ext f; simp only [mem_eventuallyNCyclicSet, Finset.mem_biUnion, Finset.mem_filter,
    isEventuallyNCyclic_iff_cyclicPart]
  exact ⟨fun ⟨_, h⟩ ↦ h,
    fun ⟨U, hU, hf, hC⟩ ↦ ⟨((mem_cyclicNSubgraphsOn N U _).mp hC).1, U, hU, hf, hC⟩⟩

/-- Scaled sum formula for `ecLamPoly X lam` over $N$-choice sets (`L1504`). -/
theorem nsmul_ecLamPoly_eq_sum_nChoiceSets {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    (∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)!) •
        ecLamPoly X lam =
      ((N !)^k) • ∑ U ∈ nChoiceSets X N,
        (∏ u ∈ U, MvPolynomial.X u) *
          ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F := by classical
  rw [ecLamPoly_def, eventuallyLamCyclicSet_eq_biUnion, Finset.sum_biUnion
    (pairwiseDisjoint_functionalWithCyclicOn X _ (nChoiceSets X N)),
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [sum_tupleWeight_functionalWithCyclicOn_subset MvPolynomial.X U
    (cyclicLamSubgraphsOn_subset X lam U), nsmul_eq_mul, nsmul_eq_mul,
    mul_assoc (_ : MvPolynomial (Σ i, X i) ℤ), ← mul_assoc _ (_ : MvPolynomial (Σ i, X i) ℤ),
    mul_comm _ ((cyclicLamSubgraphsOn X lam U).card : MvPolynomial (Σ i, X i) ℤ)]
  congr 1; norm_cast
  exact congrArg Nat.cast (card_cyclicLamSubgraphsOn_mul_eq X lam ((mem_nChoiceSets N U).mp hU))

/-- Division-based `MvPolynomial` sum over $N$-choice sets for `ecLamPoly X lam` (`L1504`). -/
theorem ecLamPoly_eq_sum_nChoiceSets {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    ecLamPoly X lam =
      (((N !)^k / ∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)!) : ℤ) *
        ∑ U ∈ nChoiceSets X N,
          (∏ u ∈ U, MvPolynomial.X u) *
            ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F := by classical
  have hd : 0 < ∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)! :=
    Finset.prod_pos fun l hl ↦ mul_pos (pow_pos (Finset.mem_Icc.mp hl).1 _) (Nat.factorial_pos _)
  rw [ecLamPoly_def, eventuallyLamCyclicSet_eq_biUnion, Finset.sum_biUnion
    (pairwiseDisjoint_functionalWithCyclicOn X _ (nChoiceSets X N)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [sum_tupleWeight_functionalWithCyclicOn_subset MvPolynomial.X U
    (cyclicLamSubgraphsOn_subset X lam U), ← mul_assoc]
  congr 2; exact congrArg Nat.cast (Nat.eq_div_of_mul_eq_left hd.ne'
    (card_cyclicLamSubgraphsOn_mul_eq X lam ((mem_nChoiceSets N U).mp hU)))

/-- Sum over $N$-choice sets for `ecNPoly X N` (`L1109`). -/
theorem ecNPoly_eq_sum_nChoiceSets {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N) :
    ecNPoly X N =
      (((N !)^(k - 1) * (N - 1)!) : ℤ) * ∑ U ∈ nChoiceSets X N,
        (∏ u ∈ U, MvPolynomial.X u) *
          ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F := by classical
  rw [ecNPoly_def, eventuallyNCyclicSet_eq_biUnion, Finset.sum_biUnion
    (pairwiseDisjoint_functionalWithCyclicOn X _ (nChoiceSets X N)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [sum_tupleWeight_functionalWithCyclicOn_subset MvPolynomial.X U
    (cyclicNSubgraphsOn_subset X N U),
    card_cyclicNSubgraphsOn X hN ((mem_nChoiceSets N U).mp hU), ← mul_assoc]; push_cast; rfl

/-- Sum over $1$-choice sets for `ecPoly X` (`L775`). -/
theorem ecPoly_eq_sum_choiceSets {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    ecPoly X = ∑ U ∈ nChoiceSets X 1,
      (∏ u ∈ U, MvPolynomial.X u) *
        ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F := by
  rw [ecPoly_eq_ecNPoly_one, ecNPoly_eq_sum_nChoiceSets X Nat.one_pos]; simp

/-- Polynomial ratio identity `(∏ l l^{m_l} m_l!) • P_λ(x) = N • P_N(x)` (`L1510`). -/
theorem plambda_pn_ratio_nsmul {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N) (lam : Nat.Partition N) :
    (∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)!) •
        ecLamPoly X lam = N • ecNPoly X N := by
  rw [nsmul_ecLamPoly_eq_sum_nChoiceSets, ecNPoly_eq_sum_nChoiceSets X hN, nsmul_eq_mul,
    nsmul_eq_mul, ← mul_assoc]
  congr 1; norm_cast; apply congrArg Nat.cast
  rw [mul_left_comm N ((N !)^(k - 1)), Nat.mul_factorial_pred hN.ne', ← pow_succ,
    Nat.sub_add_cancel (NeZero.pos k)]

/-- Cardinality ratio identity `(∏ l l^{m_l} m_l!) * #EC(λ) = N * #EC(N)` (`L1510`). -/
theorem card_eventuallyLamCyclic_ratio_mul {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N) (lam : Nat.Partition N) :
    (∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)!) *
        (eventuallyLamCyclicSet X lam).card = N * (eventuallyNCyclicSet X N).card := by
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) (plambda_pn_ratio_nsmul X hN lam)
  rw [map_nsmul, map_nsmul, eval_ecLamPoly_one, eval_ecNPoly_one,
    nsmul_eq_mul, nsmul_eq_mul] at hev; exact Int.ofNat.inj hev

/-- Cardinality of `eventuallyNCyclicSet X N` expressed as a sum over $N$-choice sets. -/
theorem card_eventuallyNCyclic_eq_sum_nChoiceSets {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N) :
    (eventuallyNCyclicSet X N).card =
      (N !)^(k - 1) * (N - 1)! * ∑ U ∈ nChoiceSets X N, (rootedForestsOn X U).card := by classical
  rw [eventuallyNCyclicSet_eq_biUnion, Finset.card_biUnion
    (pairwiseDisjoint_functionalWithCyclicOn X _ (nChoiceSets X N)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [card_functionalWithCyclicOn_subset U (cyclicNSubgraphsOn_subset X N U),
    card_cyclicNSubgraphsOn X hN ((mem_nChoiceSets N U).mp hU)]

/-- Number of $N$-choice sets equals `∏ i : Fin k, (Fintype.card (X i)).choose N`. -/
theorem card_nChoiceSets {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)] (N : ℕ) :
    (nChoiceSets X N).card = ∏ i : Fin k, (Fintype.card (X i)).choose N := by classical
  let e : ↥(nChoiceSets X N) ≃
      ∀ i : Fin k, ↥((Finset.univ : Finset (X i)).powersetCard N) :=
    { toFun := fun U i ↦ ⟨compSlice U.1 i, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (isNChoiceSet_def N U.1).mp ((mem_nChoiceSets N U.1).mp U.2) i⟩⟩
      invFun := fun S ↦ ⟨(finsetSigmaEquivPi X).symm (fun i ↦ (S i).1),
        (mem_nChoiceSets N _).mpr ((isNChoiceSet_def _ _).mpr fun i ↦ by
          rw [← finsetSigmaEquivPi_apply X, (finsetSigmaEquivPi X).apply_symm_apply]
          exact (Finset.mem_powersetCard.mp (S i).2).2)⟩
      left_inv := fun U ↦ Subtype.ext <| Finset.ext fun ⟨i, x⟩ ↦ by simp
      right_inv := fun S ↦ funext fun i ↦ Subtype.ext <| Finset.ext fun x ↦ by simp }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]; simp

/-- The number of rooted spanning in-forests `|(rootedForestsOn X U)|` is the same for all
$N$-choice sets `U`. -/
theorem card_rootedForestsOn_eq_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {N : ℕ} {U₁ U₂ : Finset (Σ i : Fin k, X i)}
    (h₁ : IsNChoiceSet N U₁) (h₂ : IsNChoiceSet N U₂) :
    (rootedForestsOn X U₁).card = (rootedForestsOn X U₂).card := by classical
  suffices hle : ∀ {V₁ V₂ : Finset (Σ i : Fin k, X i)}, IsNChoiceSet N V₁ → IsNChoiceSet N V₂ →
      (rootedForestsOn X V₁).card ≤ (rootedForestsOn X V₂).card from
    le_antisymm (hle h₁ h₂) (hle h₂ h₁)
  intro V₁ V₂ hv₁ hv₂
  have hcard (i : Fin k) : (compSlice V₁ i).card = (compSlice V₂ i).card :=
    ((isNChoiceSet_def N V₁).mp hv₁ i).trans ((isNChoiceSet_def N V₂).mp hv₂ i).symm
  let e₁ (i : Fin k) : {x // x ∈ compSlice V₁ i} ≃ {x // x ∈ compSlice V₂ i} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard i)
  let e₂ (i : Fin k) : {x // x ∉ compSlice V₁ i} ≃ {x // x ∉ compSlice V₂ i} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard i])
  let π (i : Fin k) : Equiv.Perm (X i) := (Equiv.sumCompl (· ∈ compSlice V₁ i)).symm.trans
    ((Equiv.sumCongr (e₁ i) (e₂ i)).trans (Equiv.sumCompl (· ∈ compSlice V₂ i)))
  have hπ i x : π i x ∈ compSlice V₂ i ↔ x ∈ compSlice V₁ i := by
    by_cases hx : x ∈ compSlice V₁ i <;> [simp [π, hx]; simp [π, hx, (e₂ i ⟨x, hx⟩).2]]
  let σV : Equiv.Perm (Σ i : Fin k, X i) := Equiv.sigmaCongrRight π
  let σE : Equiv.Perm (CyclicEdge X) :=
    { toFun := fun ⟨i, u, v⟩ ↦ ⟨i, π i u, π (i + 1) v⟩
      invFun := fun ⟨i, u, v⟩ ↦ ⟨i, (π i).symm u, (π (i + 1)).symm v⟩
      left_inv := fun ⟨i, u, v⟩ ↦ by simp, right_inv := fun ⟨i, u, v⟩ ↦ by simp }
  have hUeq : V₁.map σV.toEmbedding = V₂ := by
    ext ⟨i, x⟩; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨⟨j, y⟩, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨⟨i, (π i).symm x⟩,
      (mem_compSlice V₁ i _).mp ((hπ i _).mp (by simpa using (mem_compSlice V₂ i x).mpr hx)),
      by simp [σV]⟩⟩
    obtain rfl : j = i := congrArg Sigma.fst hxy
    obtain rfl : π j y = x := eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
    exact (mem_compSlice V₂ j _).mp ((hπ j y).mpr ((mem_compSlice V₁ j y).mpr hy))
  refine Finset.card_le_card_of_injOn (fun F ↦ F.map σE.toEmbedding) (fun F hF ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective σE.toEmbedding h)
  obtain ⟨hfor, hroots⟩ := (mem_rootedForestsOn V₁ F).mp hF
  obtain ⟨hOut, hAcyc⟩ := (DirectedMultigraph.isInForest_def _ _).mp hfor
  have hsrc e : (cyclicDigraph X).src (σE e) = σV ((cyclicDigraph X).src e) := by
    rcases e with ⟨i, u, v⟩; rw [cyclicDigraph_src, cyclicDigraph_src]; rfl
  have htgt e : (cyclicDigraph X).tgt (σE e) = σV ((cyclicDigraph X).tgt e) := by
    rcases e with ⟨i, u, v⟩; rw [cyclicDigraph_tgt, cyclicDigraph_tgt]; rfl
  dsimp only; rw [Finset.mem_coe, mem_rootedForestsOn]
  refine ⟨(DirectedMultigraph.isInForest_def _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · rintro v _ he₁' _ he₂' hs₁' hs₂'
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp he₁'
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₂'
    exact congrArg σE (hOut (σV.symm v) e₁ he₁ e₂ he₂
      (σV.injective (by rw [← hsrc]; simpa using hs₁'))
      (σV.injective (by rw [← hsrc]; simpa using hs₂')))
  · exact fun v hcyc ↦ hAcyc (σV.symm v) (Relation.TransGen.lift σV.symm
      (fun _ _ ⟨e, he, hs, ht⟩ ↦ ⟨σE.symm e,
        by obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he; simpa using ha,
        σV.injective (by rw [Equiv.apply_symm_apply, ← hsrc, Equiv.apply_symm_apply, hs]),
        σV.injective (by rw [Equiv.apply_symm_apply, ← htgt, Equiv.apply_symm_apply, ht])⟩)
      v v hcyc)
  · rw [← hUeq]; ext v; simp only [DirectedMultigraph.mem_inForestRoots,
      DirectedMultigraph.isInForestRoot_def, Finset.mem_map, Equiv.coe_toEmbedding]
    have hr : (∀ e ∈ F, (cyclicDigraph X).src e ≠ σV.symm v) ↔ σV.symm v ∈ V₁ := by
      rw [← DirectedMultigraph.isInForestRoot_def, ← DirectedMultigraph.mem_inForestRoots,
        hroots]
    refine ⟨fun h ↦ ⟨σV.symm v, hr.mp fun e he hs ↦ h (σE e) ⟨e, he, rfl⟩
        (by rw [hsrc, hs, Equiv.apply_symm_apply]), σV.apply_symm_apply v⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩ _ ⟨e, he, rfl⟩ hs
    exact hr.mpr (by simpa using hu) e he
      (σV.injective (by rw [← hsrc, hs, Equiv.symm_apply_apply]))

/-- Number of cyclic $k$-tuples with cyclic vertex set `U` is independent of `U` among
$N$-choice sets. -/
theorem card_functionalWithCyclicOn_eq_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} {U₁ U₂ : Finset (Σ i : Fin k, X i)}
    (h₁ : IsNChoiceSet N U₁) (h₂ : IsNChoiceSet N U₂) :
    (functionalWithCyclicOn X U₁).card = (functionalWithCyclicOn X U₂).card := by
  have hfilt U : functionalWithCyclicOn X U = (functionalWithCyclicOn X U).filter
      (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicSubgraphsOn X U) :=
    Finset.ext fun f ↦ ⟨fun hf ↦ Finset.mem_filter.mpr ⟨hf, by
      rw [← (mem_functionalWithCyclicOn U f).mp hf]; exact functional_cyclicPart_mem f⟩,
      fun h ↦ (Finset.mem_filter.mp h).1⟩
  rw [hfilt U₁, hfilt U₂, card_functionalWithCyclicOn_subset U₁ (Finset.Subset.refl _),
    card_functionalWithCyclicOn_subset U₂ (Finset.Subset.refl _),
    card_cyclicSubgraphsOn_of_isNChoiceSet X h₁, card_cyclicSubgraphsOn_of_isNChoiceSet X h₂,
    card_rootedForestsOn_eq_of_isNChoiceSet X h₁ h₂]

/-- Number of $\lambda$-cyclic $k$-tuples with cyclic vertex set `U` is independent of `U` among
$N$-choice sets. -/
theorem card_functionalWithCyclicOn_lam_eq_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N)
    {U₁ U₂ : Finset (Σ i : Fin k, X i)} (h₁ : IsNChoiceSet N U₁) (h₂ : IsNChoiceSet N U₂) :
    ((functionalWithCyclicOn X U₁).filter
        (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicLamSubgraphsOn X lam U₁)).card =
      ((functionalWithCyclicOn X U₂).filter
        (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicLamSubgraphsOn X lam U₂)).card := by
  have hd : 0 < ∏ l ∈ Finset.Icc 1 N, l ^ (lam.parts.count l) * (lam.parts.count l)! :=
    Finset.prod_pos fun l hl ↦ mul_pos (pow_pos (Finset.mem_Icc.mp hl).1 _) (Nat.factorial_pos _)
  rw [card_functionalWithCyclicOn_subset U₁ (cyclicLamSubgraphsOn_subset X lam U₁),
    card_functionalWithCyclicOn_subset U₂ (cyclicLamSubgraphsOn_subset X lam U₂),
    Nat.eq_of_mul_eq_mul_right hd ((card_cyclicLamSubgraphsOn_mul_eq X lam h₁).trans
      (card_cyclicLamSubgraphsOn_mul_eq X lam h₂).symm),
    card_rootedForestsOn_eq_of_isNChoiceSet X h₁ h₂]

/-- Number of single-$N$-cycle $k$-tuples with cyclic vertex set `U` is independent of `U` among
$N$-choice sets. -/
theorem card_functionalWithCyclicOn_n_eq_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    {U₁ U₂ : Finset (Σ i : Fin k, X i)} (h₁ : IsNChoiceSet N U₁) (h₂ : IsNChoiceSet N U₂) :
    ((functionalWithCyclicOn X U₁).filter
        (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicNSubgraphsOn X N U₁)).card =
      ((functionalWithCyclicOn X U₂).filter
        (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicNSubgraphsOn X N U₂)).card := by
  rw [card_functionalWithCyclicOn_subset U₁ (cyclicNSubgraphsOn_subset X N U₁),
    card_functionalWithCyclicOn_subset U₂ (cyclicNSubgraphsOn_subset X N U₂),
    card_cyclicNSubgraphsOn X hN h₁, card_cyclicNSubgraphsOn X hN h₂,
    card_rootedForestsOn_eq_of_isNChoiceSet X h₁ h₂]

end EventuallyCyclicPartitions

end Papers.arxiv_2604_16255
