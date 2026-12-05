module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_09154.RepresentativeSet
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected-Component Decomposition, Disconnected Counterexample, and Isolated Vertices

This module formalizes the connected-component lower bound, component decomposition theorem,
6-vertex cross-component non-decomposability example, and isolated-vertex elimination for the
Double-Partition Coloring Problem (DPCP) from Section 4 of `arXiv:2610.09154v1` under standard
Lean axioms.

## Main declarations

- **Singleton-part complement helpers (`Papers.arxiv_2610_09154`)**:
  `partOf_eq_singleton_iff`, `notMem_of_singleton_mem_of_ne`,
  `restrictPartition_compl_singleton_eq_image_diff`.
- **Connected components and disconnected non-decomposability (`Papers.arxiv_2610_09154`)**:
  `subset_connectedComponent_supp_of_isClique`, `subset_connectedComponent_supp_of_mem`,
  `IsDoublePartitionColoring.restrict_connectedComponent`,
  `IsDoublePartitionColorable.restrict_connectedComponent`,
  `doublePartitionChromaticNumber_connectedComponent_le`,
  `isDoublePartitionColorable_iff_forall_connectedComponent`,
  `isDPCPFeasible_iff_forall_connectedComponent`,
  `doublePartitionChromaticNumber_eq_iSup_connectedComponent`,
  `doublePartitionChromaticNumber_eq_sup'_connectedComponent`,
  `disconnectedExampleGraph`, `disconnectedExampleQ`,
  `disconnectedExampleComp₁`, `disconnectedExampleComp₂`,
  `supp_disconnectedExampleComp₁`, `supp_disconnectedExampleComp₂`,
  `disconnectedExample_components`,
  `doublePartitionChromaticNumber_disconnectedExampleComp₁`,
  `doublePartitionChromaticNumber_disconnectedExampleComp₂`,
  `doublePartitionChromaticNumber_disconnectedExample`.
- **Isolated vertex removal (`Papers.arxiv_2610_09154`)**:
  `singleton_mem_of_isolated`, `restrictPartition_compl_isolated_eq_image_diff`,
  `isDoublePartitionColorable_induce_compl_isolated_iff`,
  `isDPCPFeasible_induce_compl_isolated_iff`,
  `doublePartitionChromaticNumber_induce_compl_isolated`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{fig:nocon}` (lines 723–762): clique containment in connected components, component
  restriction lower bound `doublePartitionChromaticNumber_connectedComponent_le`, and the
  6-vertex disconnected example whose two `P₃` components have chromatic number `2` while the
  combined instance has double-partition chromatic number `3`.
- `\label{connectedcomponentsandisolatedvertices}` (lines 766–774): component decomposition of
  feasibility and maximum formula for the double-partition chromatic number when each `q ∈ Q` is
  contained in a single connected component.
- `\label{Isolated}` (lines 778–786): preservation of feasibility and double-partition chromatic
  number under removal of an isolated vertex when `|V| ≥ 2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

section SingletonComplementHelpers

variable {V : Type*} {P : Set (Set V)}

/-- For a partition `P` of `V`, `partOf hP v = {v}` holds if and only if `{v} ∈ P`. -/
theorem partOf_eq_singleton_iff (hP : Setoid.IsPartition P) {v : V} :
    partOf hP v = {v} ↔ ({v} : Set V) ∈ P :=
  ⟨fun h ↦ h ▸ partOf_mem hP v, fun h ↦ partOf_eq_of_mem hP h rfl⟩

/-- If `{v} ∈ P` for a partition `P` of `V`, then no part `p ∈ P` distinct from `{v}` contains
`v`. -/
theorem notMem_of_singleton_mem_of_ne (hP : Setoid.IsPartition P) {v : V}
    (hv : ({v} : Set V) ∈ P) {p : Set V} (hp : p ∈ P) (hne : p ≠ {v}) : v ∉ p :=
  fun hvp ↦ hne (Setoid.eq_of_mem_eqv_class hP.2 hp hvp hv rfl)

/-- When `{v} ∈ P`, deleting `v` drops `{v}` and preserves all other parts of `P`:
`restrictPartition P {v}ᶜ = (Subtype.val ⁻¹' ·) '' (P \ {{v}})`. -/
theorem restrictPartition_compl_singleton_eq_image_diff (hP : Setoid.IsPartition P) {v : V}
    (hv : ({v} : Set V) ∈ P) :
    restrictPartition P {v}ᶜ = (fun p ↦ Subtype.val ⁻¹' p) '' (P \ {{v}}) := by
  ext q
  simp only [mem_restrictPartition_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxp⟩, p, hp, rfl⟩
    exact ⟨p, ⟨hp, fun hpv ↦ x.2 (hpv ▸ hxp)⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hne⟩, rfl⟩
    obtain ⟨w, hwp⟩ := Setoid.nonempty_of_mem_partition hP hp
    have hwv : w ≠ v := fun h ↦ notMem_of_singleton_mem_of_ne hP hv hp hne (h ▸ hwp)
    exact ⟨⟨⟨w, hwv⟩, hwp⟩, p, hp, rfl⟩

end SingletonComplementHelpers

/-! ### 1. Connected Components: Lower Bound, Decomposition, and Disconnected Example -/

section ConnectedComponents

variable {V α : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- Any clique `p` of `G` that meets a connected component `C` is contained in `C.supp`. -/
theorem subset_connectedComponent_supp_of_isClique {p : Set V} (hp : G.IsClique p)
    {C : G.ConnectedComponent} (hne : (p ∩ C.supp).Nonempty) : p ⊆ C.supp := by
  obtain ⟨u, hup, huC⟩ := hne
  intro v hvp
  rcases eq_or_ne u v with rfl | hne_uv
  · exact huC
  · exact C.mem_supp_of_adj_mem_supp huC (hp hup hvp hne_uv)

/-- When every `p ∈ P` is a clique in `G`, any `p ∈ P` intersecting `C.supp` satisfies
`p ⊆ C.supp`. -/
theorem subset_connectedComponent_supp_of_mem (hcliq : ∀ p ∈ P, G.IsClique p) {p : Set V}
    (hp : p ∈ P) {C : G.ConnectedComponent} (hne : (p ∩ C.supp).Nonempty) : p ⊆ C.supp :=
  subset_connectedComponent_supp_of_isClique (hcliq p hp) hne

/-- Restricting a double-partition coloring of `(G, P, Q)` to a connected component `C` yields a
double-partition coloring of `(C.toSimpleGraph, restrictPartition P C.supp,
restrictPartition Q C.supp)` whenever every `p ∈ P` is a clique. -/
theorem IsDoublePartitionColoring.restrict_connectedComponent (hcliq : ∀ p ∈ P, G.IsClique p)
    {c : V → Option α} (hc : IsDoublePartitionColoring G P Q c) (C : G.ConnectedComponent) :
    IsDoublePartitionColoring C.toSimpleGraph (restrictPartition P C.supp)
      (restrictPartition Q C.supp) (fun x ↦ c x.1) := by
  refine ⟨fun x y hadj a hcx hcy ↦ hc.1 hadj a hcx hcy, ?_, ?_⟩
  · rintro _ ⟨⟨x₀, hx₀⟩, p, hp, rfl⟩
    have hsub : p ⊆ C.supp := subset_connectedComponent_supp_of_mem hcliq hp ⟨x₀.1, hx₀, x₀.2⟩
    obtain ⟨w, ⟨hwp, hcw⟩, huniq⟩ := hc.existsUnique_part hp
    exact ⟨⟨w, hsub hwp⟩, ⟨hwp, hcw⟩, fun x hx ↦ Subtype.ext (huniq x.1 hx)⟩
  · rintro _ ⟨_, q, hq, rfl⟩ x y hx hy a b hcx hcy
    exact hc.eq_of_mem_part hq hx hy hcx hcy

/-- Restricting a `k`-double-partitionable instance `(G, P, Q)` with clique parts in `P` to any
connected component `C` preserves `k`-double-partition colorability. -/
theorem IsDoublePartitionColorable.restrict_connectedComponent (hcliq : ∀ p ∈ P, G.IsClique p)
    {k : ℕ} (hc : IsDoublePartitionColorable G P Q k) (C : G.ConnectedComponent) :
    IsDoublePartitionColorable C.toSimpleGraph (restrictPartition P C.supp)
      (restrictPartition Q C.supp) k :=
  let ⟨c, hc⟩ := hc; ⟨fun x ↦ c x.1, hc.restrict_connectedComponent hcliq C⟩

/-- Component restriction lower bound: when every `p ∈ P` induces a clique in `G`, the
double-partition chromatic number of every connected-component subinstance is bounded above by
`doublePartitionChromaticNumber G P Q`. -/
theorem doublePartitionChromaticNumber_connectedComponent_le (hcliq : ∀ p ∈ P, G.IsClique p)
    (C : G.ConnectedComponent) :
    doublePartitionChromaticNumber C.toSimpleGraph (restrictPartition P C.supp)
      (restrictPartition Q C.supp) ≤ doublePartitionChromaticNumber G P Q := by
  rw [le_doublePartitionChromaticNumber_iff]
  intro k hk
  exact (hk.restrict_connectedComponent hcliq C).doublePartitionChromaticNumber_le

/-- Component decomposition for `k`-double-partition colorability: when `P` partitions `V` into
cliques and every `q ∈ Q` is contained in a single connected component of `G`, `(G, P, Q)` is
`k`-double-partition colorable if and only if every connected-component subinstance is. -/
theorem isDoublePartitionColorable_iff_forall_connectedComponent (hP : Setoid.IsPartition P)
    (hcliq : ∀ p ∈ P, G.IsClique p)
    (hQ_comp : ∀ q ∈ Q, ∃ C : G.ConnectedComponent, q ⊆ C.supp) {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      ∀ C : G.ConnectedComponent,
        IsDoublePartitionColorable C.toSimpleGraph (restrictPartition P C.supp)
          (restrictPartition Q C.supp) k := by
  refine ⟨fun hk C ↦ hk.restrict_connectedComponent hcliq C, fun hall ↦ ?_⟩
  let cC : (C : G.ConnectedComponent) → C → Option (Fin k) := fun C ↦ (hall C).choose
  have hcC : ∀ C : G.ConnectedComponent, IsDoublePartitionColoring C.toSimpleGraph
      (restrictPartition P C.supp) (restrictPartition Q C.supp) (cC C) :=
    fun C ↦ (hall C).choose_spec
  let c : V → Option (Fin k) :=
    fun v ↦ cC (G.connectedComponentMk v) ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  have hc_eq : ∀ (C : G.ConnectedComponent) (v : V) (hv : v ∈ C.supp), c v = cC C ⟨v, hv⟩ := by
    intro C v hv; cases hv; rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v hadj a hcu hcv
    let C := G.connectedComponentMk u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hadj
    have hadjC : C.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact (hcC C).1 hadjC a (hc_eq C u hu ▸ hcu) (hc_eq C v hv ▸ hcv)
  · intro p hp
    obtain ⟨u₀, hu₀⟩ := Setoid.nonempty_of_mem_partition hP hp
    let C := G.connectedComponentMk u₀
    have hsub : p ⊆ C.supp := subset_connectedComponent_supp_of_mem hcliq hp ⟨u₀, hu₀, rfl⟩
    have hp' : Subtype.val ⁻¹' p ∈ restrictPartition P C.supp :=
      ⟨⟨⟨u₀, rfl⟩, hu₀⟩, p, hp, rfl⟩
    obtain ⟨x, ⟨hxp, hcx⟩, huniq⟩ := (hcC C).existsUnique_part hp'
    refine ⟨x.1, ⟨hxp, by rwa [hc_eq C x.1 x.2]⟩, fun v ⟨hvp, hcv⟩ ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨v, hsub hvp⟩ ⟨hvp, by rwa [← hc_eq C v (hsub hvp)]⟩)
  · intro q hq u v huq hvq a b hcu hcv
    obtain ⟨C, hqC⟩ := hQ_comp q hq
    have huC : u ∈ C.supp := hqC huq
    have hvC : v ∈ C.supp := hqC hvq
    have hq' : Subtype.val ⁻¹' q ∈ restrictPartition Q C.supp :=
      ⟨⟨⟨u, huC⟩, huq⟩, q, hq, rfl⟩
    exact (hcC C).eq_of_mem_part hq' huq hvq (hc_eq C u huC ▸ hcu) (hc_eq C v hvC ▸ hcv)

/-- Component decomposition of feasibility on finite graphs: when `P` partitions `V` into cliques
and every `q ∈ Q` lies in a single connected component of `G`, `(G, P, Q)` is feasible if and only
if every connected-component subinstance is feasible. -/
theorem isDPCPFeasible_iff_forall_connectedComponent [Finite V] (hP : Setoid.IsPartition P)
    (hcliq : ∀ p ∈ P, G.IsClique p)
    (hQ_comp : ∀ q ∈ Q, ∃ C : G.ConnectedComponent, q ⊆ C.supp) :
    IsDPCPFeasible G P Q ↔
      ∀ C : G.ConnectedComponent,
        IsDPCPFeasible C.toSimpleGraph (restrictPartition P C.supp)
          (restrictPartition Q C.supp) := by
  refine ⟨fun ⟨k, hk⟩ C ↦ ⟨k, hk.restrict_connectedComponent hcliq C⟩, fun hall ↦ ?_⟩
  have := Fintype.ofFinite G.ConnectedComponent
  let kC : G.ConnectedComponent → ℕ := fun C ↦ (hall C).choose
  let K : ℕ := Finset.univ.sup kC
  refine ⟨K, (isDoublePartitionColorable_iff_forall_connectedComponent hP hcliq hQ_comp).mpr ?_⟩
  intro C
  exact (hall C).choose_spec.mono (Finset.le_sup (f := kC) (Finset.mem_univ C))

/-- Component supremum formula: when `P` partitions `V` into cliques and every `q ∈ Q` lies in a
single connected component of `G`, `doublePartitionChromaticNumber G P Q` equals the supremum of
the double-partition chromatic numbers across all connected components of `G`. -/
theorem doublePartitionChromaticNumber_eq_iSup_connectedComponent (hP : Setoid.IsPartition P)
    (hcliq : ∀ p ∈ P, G.IsClique p)
    (hQ_comp : ∀ q ∈ Q, ∃ C : G.ConnectedComponent, q ⊆ C.supp) :
    doublePartitionChromaticNumber G P Q =
      ⨆ C : G.ConnectedComponent,
        doublePartitionChromaticNumber C.toSimpleGraph (restrictPartition P C.supp)
          (restrictPartition Q C.supp) := by
  refine le_antisymm ?_ (iSup_le (doublePartitionChromaticNumber_connectedComponent_le hcliq))
  let S : ℕ∞ := ⨆ C : G.ConnectedComponent,
    doublePartitionChromaticNumber C.toSimpleGraph (restrictPartition P C.supp)
      (restrictPartition Q C.supp)
  change doublePartitionChromaticNumber G P Q ≤ S
  rcases eq_or_ne S ⊤ with htop | hne_top
  · exact htop ▸ le_top
  · rw [← ENat.natCast_toNat hne_top, doublePartitionChromaticNumber_le_iff,
      isDoublePartitionColorable_iff_forall_connectedComponent hP hcliq hQ_comp]
    intro C
    rw [← doublePartitionChromaticNumber_le_iff, ENat.natCast_toNat hne_top]
    exact le_iSup (fun D : G.ConnectedComponent ↦ doublePartitionChromaticNumber
      D.toSimpleGraph (restrictPartition P D.supp) (restrictPartition Q D.supp)) C

/-- Finite maximum formula over connected components: on a finite nonempty graph `G`, when `P`
partitions `V` into cliques and every `q ∈ Q` lies in a single connected component of `G`,
`doublePartitionChromaticNumber G P Q` equals the `Finset.sup'` maximum across all connected
components. -/
theorem doublePartitionChromaticNumber_eq_sup'_connectedComponent [Finite V] [Nonempty V]
    (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p)
    (hQ_comp : ∀ q ∈ Q, ∃ C : G.ConnectedComponent, q ⊆ C.supp) :
    doublePartitionChromaticNumber G P Q =
      (Set.finite_univ : (Set.univ : Set G.ConnectedComponent).Finite).toFinset.sup'
        (by simp [Set.univ_nonempty])
        (fun C ↦ doublePartitionChromaticNumber C.toSimpleGraph
          (restrictPartition P C.supp) (restrictPartition Q C.supp)) := by
  rw [doublePartitionChromaticNumber_eq_iSup_connectedComponent hP hcliq hQ_comp]
  exact le_antisymm
    (iSup_le fun C ↦ Finset.le_sup' (fun D : G.ConnectedComponent ↦
      doublePartitionChromaticNumber D.toSimpleGraph (restrictPartition P D.supp)
        (restrictPartition Q D.supp)) (by simp))
    (Finset.sup'_le _ _ fun C _ ↦ le_iSup (fun D : G.ConnectedComponent ↦
      doublePartitionChromaticNumber D.toSimpleGraph (restrictPartition P D.supp)
        (restrictPartition Q D.supp)) C)

private lemma supp_connectedComponentMk_eq {G : SimpleGraph V} {v₀ : V} {S : Set V}
    (hv₀ : v₀ ∈ S) (hreach : ∀ v ∈ S, G.Reachable v₀ v)
    (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) :
    (G.connectedComponentMk v₀).supp = S := by
  have hwalk : ∀ {u w : V}, G.Walk u w → u ∈ S → w ∈ S := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons a b c hadj _ ih => exact fun ha ↦ ih (hclosed a ha b hadj)
  ext w
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact ⟨fun hr ↦ Reachable.elim hr.symm fun p ↦ hwalk p hv₀, fun hw ↦ (hreach w hw).symm⟩

/-- Six-vertex disconnected graph consisting of two disjoint `P₃` paths `{0, 1, 2}` and
`{3, 4, 5}` illustrating that connected-component optimal values need not determine the global
double-partition chromatic number when `Q` crosses components. -/
def disconnectedExampleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) ∨
    (v, u) ∈ ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `disconnectedExampleGraph`. -/
instance instDecidableRelDisconnectedExampleAdj :
    DecidableRel disconnectedExampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u, v) ∈ _ ∨ (v, u) ∈ _))

/-- Cross-component second partition `{{0, 3}, {1, 5}, {2}, {4}}` on `Fin 6`. -/
def disconnectedExampleQ : Set (Set (Fin 6)) := {{0, 3}, {1, 5}, {2}, {4}}

/-- `disconnectedExampleQ` is a partition of `Fin 6`. -/
theorem isPartition_disconnectedExampleQ : Setoid.IsPartition disconnectedExampleQ := by
  let S : Finset (Finset (Fin 6)) := {{0, 3}, {1, 5}, {2}, {4}}
  have hne : ∀ s ∈ S, s.Nonempty := by decide
  have hcov : ∀ v : Fin 6, ∃ s ∈ S, v ∈ s := by decide
  have hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint s t := by decide
  have heq : disconnectedExampleQ = ((↑) : Finset (Fin 6) → Set (Fin 6)) '' (S : Set _) := by
    simp [disconnectedExampleQ, S]
  rw [heq]
  refine ⟨?_, fun v ↦ ?_⟩
  · rintro ⟨s, hs, hse⟩
    exact (hne s hs).ne_empty (Finset.coe_eq_empty.mp hse)
  · obtain ⟨s, hsS, hvs⟩ := hcov v
    refine ⟨(s : Set (Fin 6)), ⟨⟨s, hsS, rfl⟩, hvs⟩, ?_⟩
    rintro _ ⟨⟨t, htS, rfl⟩, hvt⟩
    by_contra hne_st
    exact Finset.disjoint_left.mp
      (hdisj t htS s hsS fun h ↦ hne_st (congrArg ((↑) : Finset (Fin 6) → Set (Fin 6)) h)) hvt hvs

/-- Every singleton part in `singletonPartition (Fin 6)` is a clique in
`disconnectedExampleGraph`. -/
theorem isClique_singletonPartition_disconnectedExample :
    ∀ p ∈ singletonPartition (Fin 6), disconnectedExampleGraph.IsClique p := by
  rintro _ ⟨v, rfl⟩
  exact Set.subsingleton_singleton.pairwise _

/-- First connected component `{0, 1, 2}` of `disconnectedExampleGraph`. -/
def disconnectedExampleComp₁ : disconnectedExampleGraph.ConnectedComponent :=
  disconnectedExampleGraph.connectedComponentMk 0

/-- Second connected component `{3, 4, 5}` of `disconnectedExampleGraph`. -/
def disconnectedExampleComp₂ : disconnectedExampleGraph.ConnectedComponent :=
  disconnectedExampleGraph.connectedComponentMk 3

/-- The support of `disconnectedExampleComp₁` is `{0, 1, 2}`. -/
theorem supp_disconnectedExampleComp₁ : disconnectedExampleComp₁.supp = {0, 1, 2} := by
  have hcl : ∀ u ∈ ({0, 1, 2} : Finset (Fin 6)),
      ∀ w : Fin 6, disconnectedExampleGraph.Adj u w → w ∈ ({0, 1, 2} : Finset (Fin 6)) := by decide
  refine supp_connectedComponentMk_eq (by simp) (fun v hv ↦ ?_) (fun u hu w hadj ↦ ?_)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : disconnectedExampleGraph.Adj 0 1)).trans
        (Adj.reachable (by decide))
  · simpa using hcl u (by simpa using hu) w hadj

/-- The support of `disconnectedExampleComp₂` is `{3, 4, 5}`. -/
theorem supp_disconnectedExampleComp₂ : disconnectedExampleComp₂.supp = {3, 4, 5} := by
  have hcl : ∀ u ∈ ({3, 4, 5} : Finset (Fin 6)),
      ∀ w : Fin 6, disconnectedExampleGraph.Adj u w → w ∈ ({3, 4, 5} : Finset (Fin 6)) := by decide
  refine supp_connectedComponentMk_eq (by simp) (fun v hv ↦ ?_) (fun u hu w hadj ↦ ?_)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : disconnectedExampleGraph.Adj 3 4)).trans
        (Adj.reachable (by decide))
  · simpa using hcl u (by simpa using hu) w hadj

/-- `disconnectedExampleComp₁` and `disconnectedExampleComp₂` are distinct and exhaust all
connected components of `disconnectedExampleGraph`. -/
theorem disconnectedExample_components :
    disconnectedExampleComp₁ ≠ disconnectedExampleComp₂ ∧
      ∀ C : disconnectedExampleGraph.ConnectedComponent,
        C = disconnectedExampleComp₁ ∨ C = disconnectedExampleComp₂ := by
  refine ⟨fun h ↦ ?_, fun C ↦ ?_⟩
  · have hsupp := congrArg ConnectedComponent.supp h
    rw [supp_disconnectedExampleComp₁, supp_disconnectedExampleComp₂] at hsupp
    have : (0 : Fin 6) ∈ ({3, 4, 5} : Set (Fin 6)) := hsupp ▸ (by simp)
    simp at this
  · obtain ⟨v, hv⟩ := C.nonempty_supp
    have hsplit : v ∈ ({0, 1, 2} : Set (Fin 6)) ∨ v ∈ ({3, 4, 5} : Set (Fin 6)) := by
      fin_cases v <;> simp
    rcases hsplit with hv₁ | hv₂
    · exact Or.inl (ConnectedComponent.eq_of_common_vertex hv
        (supp_disconnectedExampleComp₁ ▸ hv₁))
    · exact Or.inr (ConnectedComponent.eq_of_common_vertex hv
        (supp_disconnectedExampleComp₂ ▸ hv₂))

private lemma restrictPartition_singletonPartition (U : Set V) :
    restrictPartition (singletonPartition V) U = singletonPartition U := by
  ext q
  simp only [mem_restrictPartition_iff, mem_singletonPartition_iff]
  refine ⟨?_, fun ⟨x, hq⟩ ↦ ⟨hq ▸ Set.singleton_nonempty x, {x.1}, ⟨x.1, rfl⟩, ?_⟩⟩
  · rintro ⟨hne, _, ⟨v, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := hne
    have hxv : x.1 = v := hx
    exact ⟨x, Set.ext fun y ↦ by simp [Subtype.ext_iff, hxv]⟩
  · ext y; simp [hq, Subtype.ext_iff]

/-- The first connected-component subinstance of `disconnectedExampleGraph` has double-partition
chromatic number `2`. -/
theorem doublePartitionChromaticNumber_disconnectedExampleComp₁ :
    doublePartitionChromaticNumber disconnectedExampleComp₁.toSimpleGraph
      (restrictPartition (singletonPartition (Fin 6)) disconnectedExampleComp₁.supp)
      (restrictPartition disconnectedExampleQ disconnectedExampleComp₁.supp) = 2 := by
  have hQ₁ : restrictPartition disconnectedExampleQ disconnectedExampleComp₁.supp =
      singletonPartition disconnectedExampleComp₁.supp := by
    ext q
    simp only [mem_restrictPartition_iff, mem_singletonPartition_iff]
    refine ⟨?_, fun ⟨x, hq⟩ ↦ ⟨hq ▸ Set.singleton_nonempty x, ?_⟩⟩
    · rintro ⟨hne, p, hp, rfl⟩
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, Set.ext fun y ↦ ⟨fun hy ↦ Subtype.ext ?_, fun hy ↦ hy ▸ hx⟩⟩
      have hxC : x.1 ∈ ({0, 1, 2} : Set (Fin 6)) := supp_disconnectedExampleComp₁ ▸ x.2
      have hyC : y.1 ∈ ({0, 1, 2} : Set (Fin 6)) := supp_disconnectedExampleComp₁ ▸ y.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxC hyC
      rcases hp with rfl | rfl | rfl | rfl <;>
        (rcases hxC with h1 | h1 | h1 <;> rcases hyC with h2 | h2 | h2 <;> simp_all)
    · have hxC : x.1 ∈ ({0, 1, 2} : Set (Fin 6)) := supp_disconnectedExampleComp₁ ▸ x.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxC
      rcases hxC with hx0 | hx1 | hx2
      · refine ⟨{0, 3}, by simp [disconnectedExampleQ], hq.trans (Set.ext fun y ↦ ?_)⟩
        have hyC : y.1 ∈ ({0, 1, 2} : Set (Fin 6)) := supp_disconnectedExampleComp₁ ▸ y.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyC
        rcases hyC with h | h | h <;> simp [Subtype.ext_iff, hx0, h]
      · refine ⟨{1, 5}, by simp [disconnectedExampleQ], hq.trans (Set.ext fun y ↦ ?_)⟩
        have hyC : y.1 ∈ ({0, 1, 2} : Set (Fin 6)) := supp_disconnectedExampleComp₁ ▸ y.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyC
        rcases hyC with h | h | h <;> simp [Subtype.ext_iff, hx1, h]
      · refine ⟨{2}, by simp [disconnectedExampleQ], hq.trans (Set.ext fun y ↦ ?_)⟩
        simp [Subtype.ext_iff, hx2]
  rw [restrictPartition_singletonPartition, hQ₁, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl,
    doublePartitionChromaticNumber_eq_natCast_iff]
  have hval₁ : ∀ u v : Fin 6, disconnectedExampleGraph.Adj u v →
      (if u = 1 ∨ u = 4 then (1 : Fin 2) else 0) ≠
        (if v = 1 ∨ v = 4 then 1 else 0) := by decide
  refine ⟨(isDoublePartitionColorable_singleton_singleton
      (G := disconnectedExampleComp₁.toSimpleGraph)).mpr
      ⟨Coloring.mk (fun x ↦ if x.1 = 1 ∨ x.1 = 4 then 1 else 0) fun hadj ↦ hval₁ _ _ hadj⟩,
    fun m hm hcol ↦ ?_⟩
  obtain ⟨C⟩ := (isDoublePartitionColorable_singleton_singleton
    (G := disconnectedExampleComp₁.toSimpleGraph)).mp hcol
  have hx0 : (0 : Fin 6) ∈ disconnectedExampleComp₁.supp := by
    rw [supp_disconnectedExampleComp₁]; simp
  have hx1 : (1 : Fin 6) ∈ disconnectedExampleComp₁.supp := by
    rw [supp_disconnectedExampleComp₁]; simp
  have hne : C ⟨0, hx0⟩ ≠ C ⟨1, hx1⟩ := C.valid (by decide : disconnectedExampleGraph.Adj 0 1)
  omega

/-- The second connected-component subinstance of `disconnectedExampleGraph` has double-partition
chromatic number `2`. -/
theorem doublePartitionChromaticNumber_disconnectedExampleComp₂ :
    doublePartitionChromaticNumber disconnectedExampleComp₂.toSimpleGraph
      (restrictPartition (singletonPartition (Fin 6)) disconnectedExampleComp₂.supp)
      (restrictPartition disconnectedExampleQ disconnectedExampleComp₂.supp) = 2 := by
  have hQ₂ : restrictPartition disconnectedExampleQ disconnectedExampleComp₂.supp =
      singletonPartition disconnectedExampleComp₂.supp := by
    ext q
    simp only [mem_restrictPartition_iff, mem_singletonPartition_iff]
    refine ⟨?_, fun ⟨x, hq⟩ ↦ ⟨hq ▸ Set.singleton_nonempty x, ?_⟩⟩
    · rintro ⟨hne, p, hp, rfl⟩
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, Set.ext fun y ↦ ⟨fun hy ↦ Subtype.ext ?_, fun hy ↦ hy ▸ hx⟩⟩
      have hxC : x.1 ∈ ({3, 4, 5} : Set (Fin 6)) := supp_disconnectedExampleComp₂ ▸ x.2
      have hyC : y.1 ∈ ({3, 4, 5} : Set (Fin 6)) := supp_disconnectedExampleComp₂ ▸ y.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxC hyC
      rcases hp with rfl | rfl | rfl | rfl <;>
        (rcases hxC with h1 | h1 | h1 <;> rcases hyC with h2 | h2 | h2 <;> simp_all)
    · have hxC : x.1 ∈ ({3, 4, 5} : Set (Fin 6)) := supp_disconnectedExampleComp₂ ▸ x.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxC
      rcases hxC with hx3 | hx4 | hx5
      · refine ⟨{0, 3}, by simp [disconnectedExampleQ], hq.trans (Set.ext fun y ↦ ?_)⟩
        have hyC : y.1 ∈ ({3, 4, 5} : Set (Fin 6)) := supp_disconnectedExampleComp₂ ▸ y.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyC
        rcases hyC with h | h | h <;> simp [Subtype.ext_iff, hx3, h]
      · refine ⟨{4}, by simp [disconnectedExampleQ], hq.trans (Set.ext fun y ↦ ?_)⟩
        simp [Subtype.ext_iff, hx4]
      · refine ⟨{1, 5}, by simp [disconnectedExampleQ], hq.trans (Set.ext fun y ↦ ?_)⟩
        have hyC : y.1 ∈ ({3, 4, 5} : Set (Fin 6)) := supp_disconnectedExampleComp₂ ▸ y.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyC
        rcases hyC with h | h | h <;> simp [Subtype.ext_iff, hx5, h]
  rw [restrictPartition_singletonPartition, hQ₂, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl,
    doublePartitionChromaticNumber_eq_natCast_iff]
  have hval₂ : ∀ u v : Fin 6, disconnectedExampleGraph.Adj u v →
      (if u = 1 ∨ u = 4 then (1 : Fin 2) else 0) ≠
        (if v = 1 ∨ v = 4 then 1 else 0) := by decide
  refine ⟨(isDoublePartitionColorable_singleton_singleton
      (G := disconnectedExampleComp₂.toSimpleGraph)).mpr
      ⟨Coloring.mk (fun x ↦ if x.1 = 1 ∨ x.1 = 4 then 1 else 0) fun hadj ↦ hval₂ _ _ hadj⟩,
    fun m hm hcol ↦ ?_⟩
  obtain ⟨C⟩ := (isDoublePartitionColorable_singleton_singleton
    (G := disconnectedExampleComp₂.toSimpleGraph)).mp hcol
  have hx3 : (3 : Fin 6) ∈ disconnectedExampleComp₂.supp := by
    rw [supp_disconnectedExampleComp₂]; simp
  have hx4 : (4 : Fin 6) ∈ disconnectedExampleComp₂.supp := by
    rw [supp_disconnectedExampleComp₂]; simp
  have hne : C ⟨3, hx3⟩ ≠ C ⟨4, hx4⟩ := C.valid (by decide : disconnectedExampleGraph.Adj 3 4)
  omega

/-- Although both connected-component subinstances have double-partition chromatic number `2`, the
combined instance `(disconnectedExampleGraph, singletonPartition (Fin 6), disconnectedExampleQ)`
has double-partition chromatic number `3`. -/
theorem doublePartitionChromaticNumber_disconnectedExample :
    doublePartitionChromaticNumber disconnectedExampleGraph (singletonPartition (Fin 6))
      disconnectedExampleQ = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) by rfl, doublePartitionChromaticNumber_eq_natCast_iff]
  refine ⟨?_, fun m hm hcol ↦ ?_⟩
  · let f : Fin 6 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 1
    have hprop_f : ∀ u v : Fin 6, disconnectedExampleGraph.Adj u v → f u ≠ f v := by decide
    refine ⟨fun v ↦ some (f v), ?_, fun p hp ↦ ?_, ?_⟩
    · intro u v hadj a hcu hcv
      rw [Option.some.injEq] at hcu hcv
      exact hprop_f u v hadj (hcu.trans hcv.symm)
    · obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hp
      exact ⟨v, ⟨rfl, by simp⟩, fun u hu ↦ hu.1⟩
    · rintro q (rfl | rfl | rfl | rfl) u v hu hv a b hcu hcv <;>
        (rw [Option.some.injEq] at hcu hcv; subst hcu; subst hcv;
         fin_cases u <;> fin_cases v <;> simp_all [f])
  · obtain ⟨c, hc⟩ := hcol.mono (Nat.le_of_lt_succ hm)
    have hall : ∀ v : Fin 6, ∃ a : Fin 2, c v = some a := fun v ↦
      Option.isSome_iff_exists.mp (hc.isSome_of_singleton_mem (singleton_mem_singletonPartition v))
    obtain ⟨a0, h0⟩ := hall 0
    obtain ⟨a1, h1⟩ := hall 1
    obtain ⟨a3, h3⟩ := hall 3
    obtain ⟨a4, h4⟩ := hall 4
    obtain ⟨a5, h5⟩ := hall 5
    have hne01 : a0 ≠ a1 :=
      hc.1.ne_of_adj (by decide : disconnectedExampleGraph.Adj 0 1) h0 h1
    have hne34 : a3 ≠ a4 :=
      hc.1.ne_of_adj (by decide : disconnectedExampleGraph.Adj 3 4) h3 h4
    have hne45 : a4 ≠ a5 :=
      hc.1.ne_of_adj (by decide : disconnectedExampleGraph.Adj 4 5) h4 h5
    have heq03 : a0 = a3 :=
      hc.eq_of_mem_part (by simp [disconnectedExampleQ] : ({0, 3} : Set (Fin 6)) ∈ _)
        (by simp) (by simp) h0 h3
    have heq15 : a1 = a5 :=
      hc.eq_of_mem_part (by simp [disconnectedExampleQ] : ({1, 5} : Set (Fin 6)) ∈ _)
        (by simp) (by simp) h1 h5
    omega

end ConnectedComponents

/-! ### 2. Isolated Vertex Removal -/

section IsolatedVertex

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- When `P` partitions `V` into cliques of `G`, any isolated vertex `v` of `G` forms a singleton
part `{v} ∈ P`. -/
theorem singleton_mem_of_isolated (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p)
    {v : V} (hisol : ∀ w : V, ¬ G.Adj v w) : ({v} : Set V) ∈ P := by
  rw [← partOf_eq_singleton_iff hP]
  refine Set.Subset.antisymm (fun w hw ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr (mem_partOf hP v))
  by_contra hne
  exact hisol w (hcliq (partOf hP v) (partOf_mem hP v) (mem_partOf hP v) hw (Ne.symm hne))

/-- For an isolated vertex `v` under a clique partition `P`, restricting `P` to `{v}ᶜ` equals
`(Subtype.val ⁻¹' ·) '' (P \ {{v}})`. -/
theorem restrictPartition_compl_isolated_eq_image_diff (hP : Setoid.IsPartition P)
    (hcliq : ∀ p ∈ P, G.IsClique p) {v : V} (hisol : ∀ w : V, ¬ G.Adj v w) :
    restrictPartition P {v}ᶜ = (fun p ↦ Subtype.val ⁻¹' p) '' (P \ {{v}}) :=
  restrictPartition_compl_singleton_eq_image_diff hP (singleton_mem_of_isolated hP hcliq hisol)

/-- Removing an isolated vertex `v` when `({v}ᶜ : Set V).Nonempty` (`|V| ≥ 2`) and `P` partitions
`V` into cliques preserves and reflects `k`-double-partition colorability. -/
theorem isDoublePartitionColorable_induce_compl_isolated_iff (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (hcliq : ∀ p ∈ P, G.IsClique p) {v : V}
    (hisol : ∀ w : V, ¬ G.Adj v w) (hne : ({v}ᶜ : Set V).Nonempty) {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      IsDoublePartitionColorable (G.induce {v}ᶜ) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) k := by
  have hsv : ({v} : Set V) ∈ P := singleton_mem_of_isolated hP hcliq hisol
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun x ↦ c x.1, fun x y hxy a hcx hcy ↦ hc.1 hxy a hcx hcy, ?_, ?_⟩
    · rintro _ ⟨⟨x₀, hx₀⟩, p, hp, rfl⟩
      have hv_not : v ∉ p := notMem_of_singleton_mem_of_ne hP hsv hp (fun h ↦ x₀.2 (h ▸ hx₀))
      obtain ⟨w, ⟨hwp, hcw⟩, huniq⟩ := hc.existsUnique_part hp
      exact ⟨⟨w, fun hwv ↦ hv_not (hwv ▸ hwp)⟩, ⟨hwp, hcw⟩,
        fun x hx ↦ Subtype.ext (huniq x.1 hx)⟩
    · rintro _ ⟨_, q, hq, rfl⟩ x y hx hy a b hcx hcy
      exact hc.eq_of_mem_part hq hx hy hcx hcy
  · rintro ⟨c', hc'⟩
    classical
    obtain ⟨w₀, hw₀⟩ := hne
    let x₀ : ({v}ᶜ : Set V) := ⟨w₀, hw₀⟩
    have hP' : Setoid.IsPartition (restrictPartition P {v}ᶜ) :=
      isPartition_restrictPartition hP {v}ᶜ
    obtain ⟨x_fb, ⟨-, hcx_fb⟩, -⟩ := hc'.existsUnique_part (partOf_mem hP' x₀)
    let S : Set ({v}ᶜ : Set V) := {x | x.1 ∈ partOf hQ v ∧ (c' x).isSome}
    let a_v : Fin k :=
      if hS : S.Nonempty then (c' hS.choose).get hS.choose_spec.2 else (c' x_fb).get hcx_fb
    let c : V → Option (Fin k) := fun w ↦ if hw : w ∈ ({v}ᶜ : Set V) then c' ⟨w, hw⟩ else some a_v
    have hc_compl : ∀ z : ({v}ᶜ : Set V), c z.1 = c' z := fun z ↦ by
      dsimp only [c]; split_ifs with hz
      · rfl
      · exact (hz z.2).elim
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x y hadj a hcx hcy
      have hx : x ∈ ({v}ᶜ : Set V) := fun h ↦ hisol y (h ▸ hadj)
      have hy : y ∈ ({v}ᶜ : Set V) := fun h ↦ hisol x (h ▸ hadj.symm)
      rw [hc_compl ⟨x, hx⟩] at hcx
      rw [hc_compl ⟨y, hy⟩] at hcy
      have hadj' : (G.induce {v}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
      exact hc'.1 hadj' a hcx hcy
    · intro p hp
      by_cases hp_eq : p = {v}
      · subst hp_eq
        exact ⟨v, ⟨rfl, by simp [c]⟩, fun w ⟨hw, _⟩ ↦ Set.mem_singleton_iff.mp hw⟩
      · have hv_not : v ∉ p := notMem_of_singleton_mem_of_ne hP hsv hp hp_eq
        obtain ⟨u₀, hu₀⟩ := Setoid.nonempty_of_mem_partition hP hp
        have hp' : Subtype.val ⁻¹' p ∈ restrictPartition P {v}ᶜ :=
          ⟨⟨⟨u₀, fun h ↦ hv_not (h ▸ hu₀)⟩, hu₀⟩, p, hp, rfl⟩
        obtain ⟨x, ⟨hxp, hcx⟩, huniq⟩ := hc'.existsUnique_part hp'
        refine ⟨x.1, ⟨hxp, by rwa [hc_compl x]⟩, fun w ⟨hwp, hcw⟩ ↦ ?_⟩
        have hw : w ∈ ({v}ᶜ : Set V) := fun h ↦ hv_not (h ▸ hwp)
        exact congrArg Subtype.val (huniq ⟨w, hw⟩ ⟨hwp, by rwa [← hc_compl ⟨w, hw⟩]⟩)
    · intro q hq x y hxq hyq a b hcx hcy
      have hcol_v : ∀ (z : ({v}ᶜ : Set V)), z.1 ∈ q → v ∈ q → ∀ d, c' z = some d → a_v = d := by
        intro z hzq hvq d hcz
        have hqv : partOf hQ v = q := partOf_eq_of_mem hQ hq hvq
        have hS : S.Nonempty := ⟨z, hqv.symm ▸ hzq, by simp [hcz]⟩
        have hav : a_v = (c' hS.choose).get hS.choose_spec.2 := by
          dsimp only [a_v]; split_ifs; rfl
        have hch : c' hS.choose = some a_v := by rw [hav, Option.some_get]
        have hq' : Subtype.val ⁻¹' q ∈ restrictPartition Q {v}ᶜ := ⟨⟨z, hzq⟩, q, hq, rfl⟩
        exact hc'.eq_of_mem_part hq' (hqv ▸ hS.choose_spec.1) hzq hch hcz
      dsimp only [c] at hcx hcy
      split_ifs at hcx with hx <;> split_ifs at hcy with hy
      · have hq' : Subtype.val ⁻¹' q ∈ restrictPartition Q {v}ᶜ := ⟨⟨⟨x, hx⟩, hxq⟩, q, hq, rfl⟩
        exact hc'.eq_of_mem_part hq' hxq hyq hcx hcy
      · rw [Option.some.injEq] at hcy
        exact ((hcol_v ⟨x, hx⟩ hxq (not_not.mp hy ▸ hyq) a hcx).symm.trans hcy)
      · rw [Option.some.injEq] at hcx
        exact hcx.symm.trans (hcol_v ⟨y, hy⟩ hyq (not_not.mp hx ▸ hxq) b hcy)
      · rw [Option.some.injEq] at hcx hcy
        exact hcx.symm.trans hcy

/-- Isolated-vertex elimination (feasibility): removing an isolated vertex `v` when `|V| ≥ 2`
(`({v}ᶜ : Set V).Nonempty`) preserves and reflects DPCP feasibility. -/
theorem isDPCPFeasible_induce_compl_isolated_iff (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (hcliq : ∀ p ∈ P, G.IsClique p) {v : V}
    (hisol : ∀ w : V, ¬ G.Adj v w) (hne : ({v}ᶜ : Set V).Nonempty) :
    IsDPCPFeasible G P Q ↔
      IsDPCPFeasible (G.induce {v}ᶜ) (restrictPartition P {v}ᶜ) (restrictPartition Q {v}ᶜ) :=
  exists_congr fun _ ↦ isDoublePartitionColorable_induce_compl_isolated_iff hP hQ hcliq hisol hne

/-- Isolated-vertex elimination (chromatic number): removing an isolated vertex `v` when `|V| ≥ 2`
(`({v}ᶜ : Set V).Nonempty`) preserves the double-partition chromatic number. -/
theorem doublePartitionChromaticNumber_induce_compl_isolated (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (hcliq : ∀ p ∈ P, G.IsClique p) {v : V}
    (hisol : ∀ w : V, ¬ G.Adj v w) (hne : ({v}ᶜ : Set V).Nonempty) :
    doublePartitionChromaticNumber G P Q =
      doublePartitionChromaticNumber (G.induce {v}ᶜ) (restrictPartition P {v}ᶜ)
        (restrictPartition Q {v}ᶜ) := by
  simp only [doublePartitionChromaticNumber_def, Set.mem_ofPred_eq,
    isDoublePartitionColorable_induce_compl_isolated_iff hP hQ hcliq hisol hne]

end IsolatedVertex

end Papers.arxiv_2610_09154
