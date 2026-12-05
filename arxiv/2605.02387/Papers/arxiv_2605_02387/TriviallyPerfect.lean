module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Papers.arxiv_2605_02387.DfsSearch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Section 3 (Part 1): Trivially Perfect Graphs — Nine-Way Characterization

This module formalizes the structural characterizations of Section 3 (`main.tex:387-450`) of
Bui-Xuan–Habib–de Montgolfier–Torfs:

- **Interval graphs** (`IsIntervalGraph`) and chordality (`IsIntervalGraph.isChordal`).
- **Trivially perfect graphs** (`IsTriviallyPerfect`: `(C₄, P₄)`-free) and their recursive
  quasi-threshold generation (`IsQuasiThreshold`).
- **Lemma 1** (`\label{nottwin}`, `main.tex:441-450`): constructive `C₄`/`P₄` extraction from
  `x ~ y ~ z`, `x ≁ z`, `deg(y) ≤ deg(z)` (`c4OrP4OfFour`, `exists_c4_or_p4_of_degree_le`).
- **Theorem 2** (`main.tex:393-408`): full 9-way equivalence (`tfae_isTriviallyPerfect`) on finite
  nonempty graphs (Golumbic's `α = # maximal cliques` on induced subgraphs, recursive
  quasi-threshold construction, `(C₄, P₄)`-free, tree-poset comparability, nested-interval
  intersection, cograph ∩ interval, cograph ∩ chordal, universal-in-component elimination ordering,
  and Figure 5 two-pattern avoidance).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

universe u

section BasicDefinitions

variable {V W : Type*}

/-- A simple graph `G` is an *interval graph* (`main.tex:401, 614`) if each vertex `v` can be
assigned a nonempty closed real interval `[l v, r v]` such that distinct vertices are adjacent iff
their intervals intersect. -/
def IsIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ (l r : V → ℝ), (∀ v, l v ≤ r v) ∧
    ∀ u v : V, u ≠ v →
      (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)

/-- A simple graph `G` is a *nested-interval graph* (`main.tex:400`) if it is the intersection
graph of closed real intervals such that whenever two intervals intersect, one is contained in the
other. -/
def IsNestedIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ (l r : V → ℝ), (∀ v, l v ≤ r v) ∧
    (∀ u v : V, u ≠ v →
      (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)) ∧
    ∀ u v : V, (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty →
      Set.Icc (l u) (r u) ⊆ Set.Icc (l v) (r v) ∨ Set.Icc (l v) (r v) ⊆ Set.Icc (l u) (r u)

/-- A simple graph `G` is *trivially perfect* (`main.tex:398`, condition 3) if it contains neither
an induced `C₄` nor an induced `P₄`. -/
def IsTriviallyPerfect (G : SimpleGraph V) : Prop :=
  IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G)

theorem isTriviallyPerfect_iff {G : SimpleGraph V} :
    IsTriviallyPerfect G ↔ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G) := Iff.rfl

theorem isIntervalGraph_iff {G : SimpleGraph V} :
    IsIntervalGraph G ↔ ∃ (l r : V → ℝ), (∀ v, l v ≤ r v) ∧
      ∀ u v : V, u ≠ v →
        (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) := Iff.rfl

theorem isNestedIntervalGraph_iff {G : SimpleGraph V} :
    IsNestedIntervalGraph G ↔ ∃ (l r : V → ℝ), (∀ v, l v ≤ r v) ∧
      (∀ u v : V, u ≠ v →
        (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)) ∧
      ∀ u v : V, (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty →
        Set.Icc (l u) (r u) ⊆ Set.Icc (l v) (r v) ∨
        Set.Icc (l v) (r v) ⊆ Set.Icc (l u) (r u) :=
  Iff.rfl

/-- Recursive quasi-threshold construction (`main.tex:397`, condition 2): smallest
isomorphism-closed class of simple graphs containing single-vertex graphs and closed under
disjoint union and addition of a single universal vertex. -/
inductive IsQuasiThreshold : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_unique {V : Type u} [Unique V] (G : SimpleGraph V) : IsQuasiThreshold G
  | sum {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsQuasiThreshold G → IsQuasiThreshold H → IsQuasiThreshold (G ⊕g H)
  | addUniversal {V W : Type u} [Unique W] {G : SimpleGraph V} (H : SimpleGraph W) :
      IsQuasiThreshold G → IsQuasiThreshold (G.join H)
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsQuasiThreshold G → IsQuasiThreshold H

/-- Comparability graph of a tree-poset (`main.tex:399`, condition 4): there exists a partial order
on `V` in which `{y | y < x}` is linearly ordered for every `x`, whose comparability graph is `G`.
-/
def IsTreePosetComparability (G : SimpleGraph V) : Prop :=
  ∃ po : PartialOrder V,
    (∀ x y z : V, po.lt y x → po.lt z x → po.le y z ∨ po.le z y) ∧
    ∀ u v : V, G.Adj u v ↔ po.lt u v ∨ po.lt v u

/-- Universal-in-component elimination ordering (`main.tex:403-404`, condition 8): an ordering
`σ : Fin n ≃ V` such that every `σ i` is adjacent to every later vertex reachable from `σ i` in the
induced subgraph on `{σ j | i ≤ j}`. -/
def HasUniversalEliminationOrdering [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ σ : Fin (Fintype.card V) ≃ V,
    ∀ ⦃i j : Fin (Fintype.card V)⦄ (hij : i < j),
      (G.induce {v : V | i ≤ σ.symm v}).Reachable ⟨σ i, by simp⟩ ⟨σ j, by simp [le_of_lt hij]⟩ →
      G.Adj (σ i) (σ j)

/-- Maximum size of an independent set in a finite simple graph `G`. -/
noncomputable def maxIndepSize [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)).sup Finset.card

/-- Golumbic's condition (`main.tex:396`, condition 1): on every nonempty induced subgraph `G[S]`,
the maximum independent set size equals the number of inclusion-maximal cliques. -/
def SatisfiesGolumbicCondition [Fintype V] (G : SimpleGraph V) : Prop := by
  classical
  exact ∀ S : Set V, S.Nonempty → maxIndepSize (G.induce S) = (G.induce S).maximalCliquesFinset.card

theorem IsTriviallyPerfect.isCograph {G : SimpleGraph V} (h : IsTriviallyPerfect G) :
    G.IsCograph := h.2

theorem isTriviallyPerfect_of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsTriviallyPerfect H) : IsTriviallyPerfect G :=
  ⟨⟨fun e ↦ hH.1.false (f.comp e)⟩, ⟨fun e ↦ hH.2.false (f.comp e)⟩⟩

theorem IsTriviallyPerfect.induce {G : SimpleGraph V} (hG : IsTriviallyPerfect G) (S : Set V) :
    IsTriviallyPerfect (G.induce S) :=
  isTriviallyPerfect_of_embedding (Embedding.induce S) hG

theorem Iso.isTriviallyPerfect_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsTriviallyPerfect G ↔ IsTriviallyPerfect H :=
  ⟨isTriviallyPerfect_of_embedding e.symm.toEmbedding,
    isTriviallyPerfect_of_embedding e.toEmbedding⟩

end BasicDefinitions

section C4P4Construction

variable {V : Type*} {G : SimpleGraph V}

/-- Construct an explicit induced `C₄` or `P₄` embedding from four distinct vertices `x, y, z, t`
satisfying `x ~ y`, `y ~ z`, `z ~ t`, `x ≁ z`, and `y ≁ t`. -/
def c4OrP4OfFour [DecidableRel G.Adj] {x y z t : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzt : G.Adj z t)
    (hnxz : ¬ G.Adj x z) (hnyt : ¬ G.Adj y t)
    (hnexz : x ≠ z) (hnext : x ≠ t) (hneyt : y ≠ t) :
    (cycleGraph 4 ↪g G) ⊕ (pathGraph 4 ↪g G) :=
  let f : Fin 4 → V
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => t
  have hne01 : x ≠ y := hxy.ne
  have hne12 : y ≠ z := hyz.ne
  have hne23 : z ≠ t := hzt.ne
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals
      first
      | rfl
      | exact absurd hij hne01 | exact absurd hij.symm hne01
      | exact absurd hij hne12 | exact absurd hij.symm hne12
      | exact absurd hij hne23 | exact absurd hij.symm hne23
      | exact absurd hij hnexz | exact absurd hij.symm hnexz
      | exact absurd hij hnext | exact absurd hij.symm hnext
      | exact absurd hij hneyt | exact absurd hij.symm hneyt
  if hxt : G.Adj x t then
    Sum.inl
      { toFun := f
        inj' := hf_inj
        map_rel_iff' := fun {i j} ↦ by
          have h10 := hxy.symm; have h21 := hyz.symm; have h32 := hzt.symm; have h30 := hxt.symm
          have hn20 : ¬ G.Adj z x := fun h ↦ hnxz h.symm
          have hn31 : ¬ G.Adj t y := fun h ↦ hnyt h.symm
          fin_cases i <;> fin_cases j <;> dsimp [f]
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy⟩
          · exact ⟨fun h ↦ (hnxz h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxt⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ h10⟩
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz⟩
          · exact ⟨fun h ↦ (hnyt h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (hn20 h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ h21⟩
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hzt⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ h30⟩
          · exact ⟨fun h ↦ (hn31 h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ h32⟩
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩ }
  else
    Sum.inr
      { toFun := f
        inj' := hf_inj
        map_rel_iff' := fun {i j} ↦ by
          have h10 := hxy.symm; have h21 := hyz.symm; have h32 := hzt.symm
          have hn20 : ¬ G.Adj z x := fun h ↦ hnxz h.symm
          have hn30 : ¬ G.Adj t x := fun h ↦ hxt h.symm
          have hn31 : ¬ G.Adj t y := fun h ↦ hnyt h.symm
          fin_cases i <;> fin_cases j <;> dsimp [f]
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy⟩
          · exact ⟨fun h ↦ (hnxz h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (hxt h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ h10⟩
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz⟩
          · exact ⟨fun h ↦ (hnyt h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (hn20 h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ h21⟩
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hzt⟩
          · exact ⟨fun h ↦ (hn30 h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (hn31 h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ h32⟩
          · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩ }

/-- **Lemma 1** (`\label{nottwin}`, `main.tex:441-450`): if `x ~ y`, `y ~ z`, `x ≁ z` (`x ≠ z`),
and `degree(y) ≤ degree(z)`, then `G` contains an induced `C₄` or an induced `P₄`. -/
theorem exists_c4_or_p4_of_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hnxz : ¬ G.Adj x z) (hnexz : x ≠ z)
    (hdeg : G.degree y ≤ G.degree z) :
    Nonempty (cycleGraph 4 ↪g G) ∨ Nonempty (pathGraph 4 ↪g G) := by
  classical
  have hpriv : ∃ t ∈ G.neighborFinset z, t ∉ G.neighborFinset y ∧ t ≠ y := by
    by_contra hall
    push Not at hall
    have hsub : (G.neighborFinset z).erase y ⊆ (G.neighborFinset y).erase z := by
      intro w hw
      rw [Finset.mem_erase] at hw ⊢
      refine ⟨fun h ↦ (G.loopless.irrefl z) (h ▸ (SimpleGraph.mem_neighborFinset G z w).mp hw.2),
        ?_⟩
      by_contra hwy
      exact hw.1 (hall w hw.2 hwy)
    have hx_mem : x ∈ (G.neighborFinset y).erase z :=
      Finset.mem_erase.mpr ⟨hnexz, (SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm⟩
    have hx_not : x ∉ (G.neighborFinset z).erase y := fun h ↦
      hnxz ((SimpleGraph.mem_neighborFinset G z x).mp (Finset.mem_erase.mp h).2).symm
    have hssub : (G.neighborFinset z).erase y ⊂ (G.neighborFinset y).erase z :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hx_not (h ▸ hx_mem)⟩
    have hlt := Finset.card_lt_card hssub
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G z y).mpr hyz.symm),
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y z).mpr hyz),
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hlt
    have hy_pos : 1 ≤ G.degree y :=
      Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G y z).mpr hyz⟩
    omega
  obtain ⟨t, htz_mem, hty_nmem, hneyt⟩ := hpriv
  have hzt : G.Adj z t := (SimpleGraph.mem_neighborFinset G z t).mp htz_mem
  have hnyt : ¬ G.Adj y t := fun h ↦ hty_nmem ((SimpleGraph.mem_neighborFinset G y t).mpr h)
  have hnext : x ≠ t := fun h ↦ hnxz (h ▸ hzt.symm)
  rcases c4OrP4OfFour hxy hyz hzt hnxz hnyt hnexz hnext hneyt.symm with e | e
  · exact Or.inl ⟨e⟩
  · exact Or.inr ⟨e⟩

end C4P4Construction

section IntervalAndTheorem2

variable {V : Type*}

/-- Every finite interval graph is chordal (`main.tex:401-402`). -/
theorem IsIntervalGraph.isChordal [Finite V] {G : SimpleGraph V} (h : IsIntervalGraph G) :
    G.IsChordal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨l, r, hlr, hadj⟩ := h
  let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let lsort : List V := (priorityList e0).mergeSort (fun u v ↦ decide (r u ≤ r v))
  have hperm : lsort.Perm (priorityList e0) := List.mergeSort_perm _ _
  have hnd : lsort.Nodup := hperm.nodup_iff.mpr (nodup_priorityList e0)
  have hmem : ∀ v : V, v ∈ lsort := fun v ↦ hperm.mem_iff.mpr (mem_priorityList e0 v)
  have hlen : lsort.length = Fintype.card V := by
    rw [hperm.length_eq, length_priorityList]
  have hsorted : lsort.Pairwise (fun u v ↦ r u ≤ r v) := by
    have hp := List.pairwise_mergeSort (l := priorityList e0)
      (le := fun u v ↦ decide (r u ≤ r v))
      (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b ↦ Bool.or_eq_true_iff.mpr (by
        rcases le_total (r a) (r b) with h1 | h2
        · exact Or.inl (decide_eq_true h1)
        · exact Or.inr (decide_eq_true h2)))
    exact hp.imp fun h ↦ of_decide_eq_true h
  let σ : Fin (Fintype.card V) ≃ V := listToEquiv lsort hlen hnd hmem
  have hσ_get : ∀ (t : Fin (Fintype.card V)) (ht : t.val < lsort.length), σ t = lsort[t.val]'ht :=
    fun _ _ ↦ rfl
  refine isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, SimpleGraph.isPerfectElimination_iff.mpr
    fun i j k hij hik hjk hab hac ↦ ?_⟩
  have hri_rj : r (σ i) ≤ r (σ j) := by
    have hi : i.val < lsort.length := by rw [hlen]; exact i.isLt
    have hj : j.val < lsort.length := by rw [hlen]; exact j.isLt
    rw [hσ_get i hi, hσ_get j hj]
    exact (List.pairwise_iff_getElem.mp hsorted) i.val j.val hi hj hij
  have hri_rk : r (σ i) ≤ r (σ k) := by
    have hi : i.val < lsort.length := by rw [hlen]; exact i.isLt
    have hk : k.val < lsort.length := by rw [hlen]; exact k.isLt
    rw [hσ_get i hi, hσ_get k hk]
    exact (List.pairwise_iff_getElem.mp hsorted) i.val k.val hi hk hik
  obtain ⟨x, hx1, hx2⟩ := (hadj (σ i) (σ j) (σ.injective.ne (ne_of_lt hij))).mp hab
  obtain ⟨y, hy1, hy2⟩ := (hadj (σ i) (σ k) (σ.injective.ne (ne_of_lt hik))).mp hac
  refine (hadj (σ j) (σ k) (σ.injective.ne hjk)).mpr ⟨r (σ i), ?_, ?_⟩
  · exact ⟨le_trans hx2.1 hx1.2, hri_rj⟩
  · exact ⟨le_trans hy2.1 hy1.2, hri_rk⟩

/-- Every nested-interval graph is a cograph and an interval graph (`(5) → (6)`). -/
private lemma isNestedIntervalGraph_to_cograph_and_interval {G : SimpleGraph V}
    (h : IsNestedIntervalGraph G) : G.IsCograph ∧ IsIntervalGraph G := by
  obtain ⟨l, r, hlr, hadj, hnest⟩ := h
  refine ⟨?_, l, r, hlr, hadj⟩
  rw [isCograph_iff_forall_four]
  intro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hne_ac : a ≠ c := fun heq ↦ hnad (heq ▸ hcd)
  have hne_bd : b ≠ d := fun heq ↦ hnad (heq ▸ hab)
  have hIab : (Set.Icc (l a) (r a) ∩ Set.Icc (l b) (r b)).Nonempty :=
    (hadj a b hab.ne).mp hab
  have hIbc : (Set.Icc (l b) (r b) ∩ Set.Icc (l c) (r c)).Nonempty :=
    (hadj b c hbc.ne).mp hbc
  have hIcd : (Set.Icc (l c) (r c) ∩ Set.Icc (l d) (r d)).Nonempty :=
    (hadj c d hcd.ne).mp hcd
  have hIa_sub_b : Set.Icc (l a) (r a) ⊆ Set.Icc (l b) (r b) := by
    rcases hnest a b hIab with hsub | hsub
    · exact hsub
    · obtain ⟨x, hxb, hxc⟩ := hIbc
      exact (hnac ((hadj a c hne_ac).mpr ⟨x, hsub hxb, hxc⟩)).elim
  have hId_sub_c : Set.Icc (l d) (r d) ⊆ Set.Icc (l c) (r c) := by
    rcases hnest c d hIcd with hsub | hsub
    · obtain ⟨x, hxb, hxc⟩ := hIbc
      exact (hnbd ((hadj b d hne_bd).mpr ⟨x, hxb, hsub hxc⟩)).elim
    · exact hsub
  rcases hnest b c hIbc with hsub | hsub
  · exact hnac ((hadj a c hne_ac).mpr ⟨l a, ⟨le_rfl, hlr a⟩, hsub (hIa_sub_b ⟨le_rfl, hlr a⟩)⟩)
  · exact hnbd ((hadj b d hne_bd).mpr ⟨l d, hsub (hId_sub_c ⟨le_rfl, hlr d⟩), ⟨le_rfl, hlr d⟩⟩)

/-- Every `(C₄, P₄)`-free finite nonempty graph is recursively quasi-threshold (`(3) → (2)`). -/
private lemma isQuasiThreshold_of_isTriviallyPerfect_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      Fintype.card V = n → IsTriviallyPerfect G → IsQuasiThreshold G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G hcard hTP
    classical
    by_cases hle1 : Fintype.card V ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
      have : Unique V := { default := Classical.arbitrary V, uniq := fun x ↦ hsub.elim x _ }
      exact .of_unique G
    · have hge2 : 2 ≤ Fintype.card V := by omega
      by_cases hconn : G.Preconnected
      · obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun x : V ↦ G.degree x)
          Finset.univ_nonempty
        have hv_univ : ∀ w : V, w ≠ v → G.Adj v w := by
          intro w hne
          by_contra hnadj
          obtain ⟨p⟩ := hconn v w
          let P : ℕ → Prop := fun k ↦
            ∃ u : V, u ≠ v ∧ ¬ G.Adj v u ∧ ∃ q : G.Walk v u, q.length = k
          have hP : ∃ k, P k := ⟨p.length, w, hne, hnadj, p, rfl⟩
          obtain ⟨u, hu_ne, hu_nadj, q, hq_len⟩ := Nat.find_spec hP
          rcases q with _ | ⟨hadj1, q1⟩
          · exact hu_ne rfl
          · rename_i y
            rcases q1 with _ | ⟨hadj2, q2⟩
            · exact hu_nadj hadj1
            · rename_i x
              have hy_adj : G.Adj v y := hadj1
              have hxy_adj : G.Adj y x := hadj2
              by_cases hvx : G.Adj v x
              · have hlt : (Walk.cons hvx q2).length < Nat.find hP := by
                  rw [← hq_len]; simp
                exact Nat.find_min hP hlt ⟨u, hu_ne, hu_nadj, Walk.cons hvx q2, rfl⟩
              · have hne_xv : x ≠ v := by
                  rintro rfl
                  have hlt : q2.length < Nat.find hP := by
                    rw [← hq_len]; simp
                  exact Nat.find_min hP hlt ⟨u, hu_ne, hu_nadj, q2, rfl⟩
                have hdeg : G.degree y ≤ G.degree v := hv_max y (Finset.mem_univ y)
                rcases exists_c4_or_p4_of_degree_le G hxy_adj.symm hy_adj.symm
                    (fun h ↦ hvx h.symm) hne_xv hdeg with h1 | h2
                · exact h1.elim hTP.1.false
                · exact h2.elim hTP.2.false
        have hcomp_ne : Nonempty {x : V // x ∈ ({v}ᶜ : Set V)} := by
          obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
          exact ⟨⟨u, huv⟩⟩
        have hsum_v : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} +
            Fintype.card {x : V // x ∈ (({v}ᶜ : Set V)ᶜ)} = Fintype.card V := by
          rw [← Fintype.card_sum]
          exact Fintype.card_congr (Equiv.Set.sumCompl ({v}ᶜ : Set V))
        have huniq_v : Unique {x : V // x ∈ (({v}ᶜ : Set V)ᶜ)} :=
          { default := ⟨v, by simp⟩, uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (by simpa using hx) }
        have hcard_lt : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} < n := by
          have : Fintype.card {x : V // x ∈ (({v}ᶜ : Set V)ᶜ)} = 1 :=
            @Fintype.card_unique _ huniq_v _
          omega
        have hQT_sub : IsQuasiThreshold (G.induce ({v}ᶜ : Set V)) :=
          ih _ hcard_lt (G.induce _) rfl (hTP.induce _)
        have hall : ∀ ⦃a b : V⦄, a ∈ ({v}ᶜ : Set V) → b ∉ ({v}ᶜ : Set V) → G.Adj a b := by
          intro a b ha hb
          have hbv : b = v := by simpa using hb
          subst hbv
          exact (hv_univ a ha).symm
        have hiso : (G.induce ({v}ᶜ : Set V)).join (G.induce ({v}ᶜᶜ : Set V)) ≃g G :=
          induceComplJoinIso G ({v}ᶜ : Set V) hall
        exact .of_iso hiso (.addUniversal (G.induce (({v}ᶜ : Set V)ᶜ)) hQT_sub)
      · simp only [Preconnected, not_forall] at hconn
        obtain ⟨u₀, v₀, hnr⟩ := hconn
        let A : Set V := {w | G.Reachable u₀ w}
        have hno : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → ¬ G.Adj a b :=
          fun _ _ ha hb hadj ↦ hb (ha.trans hadj.reachable)
        have hA_ne : Nonempty A := ⟨⟨u₀, Reachable.rfl⟩⟩
        have hAc_ne : Nonempty (Aᶜ : Set V) := ⟨⟨v₀, hnr⟩⟩
        have hcard_sum : Fintype.card A + Fintype.card (Aᶜ : Set V) = Fintype.card V := by
          rw [← Fintype.card_sum]
          exact Fintype.card_congr (Equiv.Set.sumCompl A)
        have hcardA_pos : 0 < Fintype.card A := Fintype.card_pos
        have hcardAc_pos : 0 < Fintype.card (Aᶜ : Set V) := Fintype.card_pos
        have hQT_A : IsQuasiThreshold (G.induce A) :=
          ih (Fintype.card A) (by omega) (G.induce A) rfl (hTP.induce A)
        have hQT_Ac : IsQuasiThreshold (G.induce (Aᶜ : Set V)) :=
          ih (Fintype.card (Aᶜ : Set V)) (by omega) (G.induce (Aᶜ : Set V)) rfl (hTP.induce _)
        exact .of_iso (induceComplSumIso G A hno) (.sum hQT_A hQT_Ac)

/-- `(2) → (4)`: every quasi-threshold graph is the comparability graph of a tree-poset. -/
private lemma isQuasiThreshold_to_treePoset {V : Type u} {G : SimpleGraph V}
    (h : IsQuasiThreshold G) : IsTreePosetComparability G := by
  induction h with
  | @of_unique V _ G =>
    let po : PartialOrder V :=
      { le := Eq
        lt := fun _ _ ↦ False
        le_refl := fun _ ↦ rfl
        le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
        lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩
        le_antisymm := fun _ _ h _ ↦ h }
    refine ⟨po, fun _ _ _ h ↦ h.elim, fun u v ↦ ?_⟩
    rw [Subsingleton.elim u v]
    simp
  | @sum V W G H _ _ ihG ihH =>
    obtain ⟨poG, hlinG, hcmpG⟩ := ihG
    obtain ⟨poH, hlinH, hcmpH⟩ := ihH
    let leSum : V ⊕ W → V ⊕ W → Prop
      | .inl a, .inl b => poG.le a b
      | .inr a, .inr b => poH.le a b
      | _, _ => False
    let ltSum : V ⊕ W → V ⊕ W → Prop
      | .inl a, .inl b => poG.lt a b
      | .inr a, .inr b => poH.lt a b
      | _, _ => False
    let po : PartialOrder (V ⊕ W) :=
      { le := leSum
        lt := ltSum
        le_refl := fun x ↦ by cases x <;> [exact poG.le_refl _; exact poH.le_refl _]
        le_trans := fun a b c hab hbc ↦ by
          cases a <;> cases b <;> cases c <;> simp only [leSum] at hab hbc ⊢
          · exact poG.le_trans _ _ _ hab hbc
          · exact poH.le_trans _ _ _ hab hbc
        lt_iff_le_not_ge := fun a b ↦ by
          cases a <;> cases b <;> simp only [ltSum, leSum]
          · exact poG.lt_iff_le_not_ge _ _
          · simp
          · simp
          · exact poH.lt_iff_le_not_ge _ _
        le_antisymm := fun a b hab hba ↦ by
          cases a <;> cases b <;> simp only [leSum] at hab hba
          · exact congrArg Sum.inl (poG.le_antisymm _ _ hab hba)
          · exact congrArg Sum.inr (poH.le_antisymm _ _ hab hba) }
    refine ⟨po, fun x y z hyx hzx ↦ ?_, fun u v ↦ ?_⟩
    · cases x <;> cases y <;> cases z
      all_goals
        first
        | exact hlinG _ _ _ hyx hzx
        | exact hlinH _ _ _ hyx hzx
        | exact False.elim hyx
        | exact False.elim hzx
    · cases u <;> cases v
      · change (G ⊕g H).Adj (.inl _) (.inl _) ↔ poG.lt _ _ ∨ poG.lt _ _
        rw [SimpleGraph.sum_adj_inl]; exact hcmpG _ _
      · change (G ⊕g H).Adj (.inl _) (.inr _) ↔ False ∨ False
        simp
      · change (G ⊕g H).Adj (.inr _) (.inl _) ↔ False ∨ False
        exact ⟨fun h ↦ (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm).elim, by simp⟩
      · change (G ⊕g H).Adj (.inr _) (.inr _) ↔ poH.lt _ _ ∨ poH.lt _ _
        rw [SimpleGraph.sum_adj_inr]; exact hcmpH _ _
  | @addUniversal V W _ G H _ ihG =>
    obtain ⟨poG, hlinG, hcmpG⟩ := ihG
    let leJoin : V ⊕ W → V ⊕ W → Prop
      | .inl a, .inl b => poG.le a b
      | .inr _, _ => True
      | .inl _, .inr _ => False
    let ltJoin : V ⊕ W → V ⊕ W → Prop
      | .inl a, .inl b => poG.lt a b
      | .inr _, .inl _ => True
      | _, .inr _ => False
    let po : PartialOrder (V ⊕ W) :=
      { le := leJoin
        lt := ltJoin
        le_refl := fun x ↦ by cases x <;> [exact poG.le_refl _; trivial]
        le_trans := fun a b c hab hbc ↦ by
          cases a <;> cases b <;> cases c <;> simp only [leJoin] at hab hbc ⊢
          · exact poG.le_trans _ _ _ hab hbc
        lt_iff_le_not_ge := fun a b ↦ by
          cases a <;> cases b <;> simp only [ltJoin, leJoin]
          · exact poG.lt_iff_le_not_ge _ _
          · simp
          · simp
          · simp
        le_antisymm := fun a b hab hba ↦ by
          cases a <;> cases b <;> simp only [leJoin] at hab hba
          · exact congrArg Sum.inl (poG.le_antisymm _ _ hab hba)
          · exact congrArg Sum.inr (Subsingleton.elim _ _) }
    refine ⟨po, fun x y z hyx hzx ↦ ?_, fun u v ↦ ?_⟩
    · cases x <;> cases y <;> cases z
      all_goals
        first
        | exact hlinG _ _ _ hyx hzx
        | exact Or.inl trivial
        | exact Or.inr trivial
        | exact False.elim hyx
    · cases u with
      | inl a =>
        cases v with
        | inl b =>
          change (G.join H).Adj (.inl a) (.inl b) ↔ poG.lt a b ∨ poG.lt b a
          simpa using hcmpG a b
        | inr b =>
          change (G.join H).Adj (.inl a) (.inr b) ↔ False ∨ True
          simp [SimpleGraph.join_adj_inl_inr]
      | inr a =>
        cases v with
        | inl b =>
          change (G.join H).Adj (.inr a) (.inl b) ↔ True ∨ False
          simp [SimpleGraph.join_adj_inr_inl]
        | inr b =>
          change (G.join H).Adj (.inr a) (.inr b) ↔ False ∨ False
          rw [Subsingleton.elim a b]; simp
  | @of_iso V W G H e _ ihG =>
    obtain ⟨poG, hlinG, hcmpG⟩ := ihG
    let po : PartialOrder W :=
      { le := fun a b ↦ poG.le (e.symm a) (e.symm b)
        lt := fun a b ↦ poG.lt (e.symm a) (e.symm b)
        le_refl := fun a ↦ poG.le_refl _
        le_trans := fun _ _ _ hab hbc ↦ poG.le_trans _ _ _ hab hbc
        lt_iff_le_not_ge := fun a b ↦ poG.lt_iff_le_not_ge _ _
        le_antisymm := fun a b hab hba ↦ e.symm.injective (poG.le_antisymm _ _ hab hba) }
    refine ⟨po, fun x y z hyx hzx ↦ hlinG _ _ _ hyx hzx, fun u v ↦ ?_⟩
    change H.Adj u v ↔ poG.lt (e.symm u) (e.symm v) ∨ poG.lt (e.symm v) (e.symm u)
    rw [← hcmpG, e.symm.map_adj_iff]

/-- `(2) → (5)`: every quasi-threshold graph is a nested-interval graph (all intervals in `[0, 1]`).
-/
private lemma isQuasiThreshold_to_nestedInterval_unit {V : Type u} {G : SimpleGraph V}
    (h : IsQuasiThreshold G) :
    ∃ (l r : V → ℝ), (∀ v, 0 ≤ l v ∧ l v ≤ r v ∧ r v ≤ 1) ∧
      (∀ u v : V, u ≠ v →
        (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)) ∧
      ∀ u v : V, (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty →
        Set.Icc (l u) (r u) ⊆ Set.Icc (l v) (r v) ∨
        Set.Icc (l v) (r v) ⊆ Set.Icc (l u) (r u) := by
  induction h with
  | of_unique G =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ ⟨le_rfl, zero_le_one, le_rfl⟩,
      fun u v huv ↦ (huv (Subsingleton.elim u v)).elim,
      fun _ _ _ ↦ Or.inl Set.Subset.rfl⟩
  | @sum V W G H _ _ ihG ihH =>
    obtain ⟨lG, rG, hbdG, hadjG, hnestG⟩ := ihG
    obtain ⟨lH, rH, hbdH, hadjH, hnestH⟩ := ihH
    let l : V ⊕ W → ℝ
      | .inl v => lG v / 3
      | .inr w => (lH w + 2) / 3
    let r : V ⊕ W → ℝ
      | .inl v => rG v / 3
      | .inr w => (rH w + 2) / 3
    have hdisj_lr : ∀ (v : V) (w : W),
        ¬ (Set.Icc (l (.inl v)) (r (.inl v)) ∩ Set.Icc (l (.inr w)) (r (.inr w))).Nonempty := by
      rintro v w ⟨x, ⟨_, h1⟩, ⟨h2, _⟩⟩
      have := hbdG v; have := hbdH w; dsimp [l, r] at h1 h2; linarith
    have hinter_inl : ∀ u v : V,
        (Set.Icc (l (.inl u)) (r (.inl u)) ∩ Set.Icc (l (.inl v)) (r (.inl v))).Nonempty ↔
        (Set.Icc (lG u) (rG u) ∩ Set.Icc (lG v) (rG v)).Nonempty := by
      intro u v
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨3 * x, ⟨by dsimp [l] at h1; linarith, by dsimp [r] at h2; linarith⟩,
          ⟨by dsimp [l] at h3; linarith, by dsimp [r] at h4; linarith⟩⟩
      · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨x / 3, ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩,
          ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩⟩
    have hinter_inr : ∀ u v : W,
        (Set.Icc (l (.inr u)) (r (.inr u)) ∩ Set.Icc (l (.inr v)) (r (.inr v))).Nonempty ↔
        (Set.Icc (lH u) (rH u) ∩ Set.Icc (lH v) (rH v)).Nonempty := by
      intro u v
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨3 * x - 2, ⟨by dsimp [l] at h1; linarith, by dsimp [r] at h2; linarith⟩,
          ⟨by dsimp [l] at h3; linarith, by dsimp [r] at h4; linarith⟩⟩
      · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨(x + 2) / 3, ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩,
          ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩⟩
    refine ⟨l, r, fun x ↦ ?_, fun u v huv ↦ ?_, fun u v hinter ↦ ?_⟩
    · cases x with
      | inl v => have := hbdG v; dsimp [l, r]; exact ⟨by linarith, by linarith, by linarith⟩
      | inr w => have := hbdH w; dsimp [l, r]; exact ⟨by linarith, by linarith, by linarith⟩
    · cases u with
      | inl a =>
        cases v with
        | inl b =>
          rw [SimpleGraph.sum_adj_inl, hadjG a b (fun h ↦ huv (congrArg Sum.inl h)), hinter_inl]
        | inr b =>
          simp only [SimpleGraph.not_adj_sum_inl_inr, false_iff]
          exact hdisj_lr a b
      | inr a =>
        cases v with
        | inl b =>
          exact ⟨fun h ↦ (SimpleGraph.not_adj_sum_inl_inr b a h.symm).elim,
            fun h ↦ (hdisj_lr b a (by rwa [Set.inter_comm])).elim⟩
        | inr b =>
          rw [SimpleGraph.sum_adj_inr, hadjH a b (fun h ↦ huv (congrArg Sum.inr h)), hinter_inr]
    · cases u with
      | inl a =>
        cases v with
        | inl b =>
          rcases hnestG a b ((hinter_inl a b).mp hinter) with hsub | hsub
          · left; intro x ⟨h1, h2⟩
            have hmem := hsub (show 3 * x ∈ Set.Icc (lG a) (rG a) from
              ⟨by dsimp [l] at h1; linarith, by dsimp [r] at h2; linarith⟩)
            exact ⟨by dsimp [l]; linarith [hmem.1], by dsimp [r]; linarith [hmem.2]⟩
          · right; intro x ⟨h1, h2⟩
            have hmem := hsub (show 3 * x ∈ Set.Icc (lG b) (rG b) from
              ⟨by dsimp [l] at h1; linarith, by dsimp [r] at h2; linarith⟩)
            exact ⟨by dsimp [l]; linarith [hmem.1], by dsimp [r]; linarith [hmem.2]⟩
        | inr b => exact (hdisj_lr a b hinter).elim
      | inr a =>
        cases v with
        | inl b => exact (hdisj_lr b a (by rwa [Set.inter_comm])).elim
        | inr b =>
          rcases hnestH a b ((hinter_inr a b).mp hinter) with hsub | hsub
          · left; intro x ⟨h1, h2⟩
            have hmem := hsub (show 3 * x - 2 ∈ Set.Icc (lH a) (rH a) from
              ⟨by dsimp [l] at h1; linarith, by dsimp [r] at h2; linarith⟩)
            exact ⟨by dsimp [l]; linarith [hmem.1], by dsimp [r]; linarith [hmem.2]⟩
          · right; intro x ⟨h1, h2⟩
            have hmem := hsub (show 3 * x - 2 ∈ Set.Icc (lH b) (rH b) from
              ⟨by dsimp [l] at h1; linarith, by dsimp [r] at h2; linarith⟩)
            exact ⟨by dsimp [l]; linarith [hmem.1], by dsimp [r]; linarith [hmem.2]⟩
  | @addUniversal V W _ G H _ ihG =>
    obtain ⟨lG, rG, hbdG, hadjG, hnestG⟩ := ihG
    let l : V ⊕ W → ℝ
      | .inl v => lG v
      | .inr _ => 0
    let r : V ⊕ W → ℝ
      | .inl v => rG v
      | .inr _ => 1
    refine ⟨l, r, fun x ↦ ?_, fun u v huv ↦ ?_, fun u v hinter ↦ ?_⟩
    · cases x with
      | inl v => exact hbdG v
      | inr _ => exact ⟨le_rfl, zero_le_one, le_rfl⟩
    · cases u with
      | inl a =>
        cases v with
        | inl b => exact hadjG a b (fun h ↦ huv (congrArg Sum.inl h))
        | inr b =>
          simp only [SimpleGraph.join_adj_inl_inr, true_iff]
          exact ⟨lG a, ⟨le_rfl, (hbdG a).2.1⟩, ⟨(hbdG a).1, le_trans (hbdG a).2.1 (hbdG a).2.2⟩⟩
      | inr a =>
        cases v with
        | inl b =>
          simp only [SimpleGraph.join_adj_inr_inl, true_iff]
          exact ⟨lG b, ⟨(hbdG b).1, le_trans (hbdG b).2.1 (hbdG b).2.2⟩, ⟨le_rfl, (hbdG b).2.1⟩⟩
        | inr b => exact (huv (congrArg Sum.inr (Subsingleton.elim a b))).elim
    · cases u with
      | inl a =>
        cases v with
        | inl b => exact hnestG a b hinter
        | inr _ =>
          left; intro x hx
          exact ⟨le_trans (hbdG a).1 hx.1, le_trans hx.2 (hbdG a).2.2⟩
      | inr _ =>
        cases v with
        | inl b =>
          right; intro x hx
          exact ⟨le_trans (hbdG b).1 hx.1, le_trans hx.2 (hbdG b).2.2⟩
        | inr _ => left; exact Set.Subset.rfl
  | @of_iso V W G H e _ ihG =>
    obtain ⟨lG, rG, hbdG, hadjG, hnestG⟩ := ihG
    refine ⟨fun w ↦ lG (e.symm w), fun w ↦ rG (e.symm w), fun w ↦ hbdG _, fun u v huv ↦ ?_,
      fun u v hinter ↦ hnestG _ _ hinter⟩
    rw [← e.symm.map_adj_iff]
    exact hadjG _ _ (e.symm.injective.ne huv)

/-- `(4) → (9)`: every finite tree-poset comparability graph admits a vertex ordering avoiding
both patterns of Figure 5. -/
private lemma isTreePosetComparability_to_patterns [Fintype V] {G : SimpleGraph V}
    (h : IsTreePosetComparability G) :
    ∃ σ : Fin (Fintype.card V) ≃ V, AvoidsTPGLeft G σ ∧ AvoidsTPGRight G σ := by
  classical
  obtain ⟨po, hlin, hcmp⟩ := h
  let _ : PartialOrder V := po
  let depth : V → ℕ := fun v ↦ (Finset.univ.filter fun y : V ↦ po.lt y v).card
  have hdepth_lt : ∀ a b : V, po.lt a b → depth a < depth b := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact lt_trans (α := V) hy hab
    · have ha_mem : a ∈ Finset.univ.filter fun y : V ↦ po.lt y b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [← heq, Finset.mem_filter] at ha_mem
      exact lt_irrefl a ha_mem.2
  let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let lsort : List V := (priorityList e0).mergeSort (fun u v ↦ decide (depth u ≤ depth v))
  have hperm : lsort.Perm (priorityList e0) := List.mergeSort_perm _ _
  have hnd : lsort.Nodup := hperm.nodup_iff.mpr (nodup_priorityList e0)
  have hmem : ∀ v : V, v ∈ lsort := fun v ↦ hperm.mem_iff.mpr (mem_priorityList e0 v)
  have hlen : lsort.length = Fintype.card V := by
    rw [hperm.length_eq, length_priorityList]
  have hsorted : lsort.Pairwise (fun u v ↦ depth u ≤ depth v) :=
    (List.pairwise_mergeSort (l := priorityList e0)
      (le := fun u v ↦ decide (depth u ≤ depth v))
      (fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b ↦ Bool.or_eq_true_iff.mpr (by
        rcases le_total (depth a) (depth b) with h1 | h2
        · exact Or.inl (decide_eq_true h1)
        · exact Or.inr (decide_eq_true h2)))).imp fun h ↦ of_decide_eq_true h
  let σ : Fin (Fintype.card V) ≃ V := listToEquiv lsort hlen hnd hmem
  have hσ_get : ∀ (t : Fin (Fintype.card V)) (ht : t.val < lsort.length), σ t = lsort[t.val]'ht :=
    fun _ _ ↦ rfl
  have hmono : ∀ ⦃i j : Fin (Fintype.card V)⦄, i < j → depth (σ i) ≤ depth (σ j) := by
    intro i j hij
    have hi : i.val < lsort.length := by rw [hlen]; exact i.isLt
    have hj : j.val < lsort.length := by rw [hlen]; exact j.isLt
    rw [hσ_get i hi, hσ_get j hj]
    exact (List.pairwise_iff_getElem.mp hsorted) i.val j.val hi hj hij
  have hadj_lt : ∀ ⦃i j : Fin (Fintype.card V)⦄, i < j → G.Adj (σ i) (σ j) →
      po.lt (σ i) (σ j) := by
    intro i j hij hadj
    rcases (hcmp _ _).mp hadj with h1 | h2
    · exact h1
    · exact (not_lt_of_ge (hmono hij) (hdepth_lt _ _ h2)).elim
  refine ⟨σ, avoidsTPGLeft_iff.mpr fun i j k hij hjk hab hbc ↦ ?_,
    avoidsTPGRight_iff.mpr fun i j k hij hjk hac hbc ↦ ?_⟩
  · have h1 := hadj_lt hij hab
    have h2 := hadj_lt hjk hbc
    exact (hcmp _ _).mpr (Or.inl (lt_trans h1 h2))
  · have h1 := hadj_lt (lt_trans hij hjk) hac
    have h2 := hadj_lt hjk hbc
    have hne : σ i ≠ σ j := σ.injective.ne (ne_of_lt hij)
    rcases hlin (σ k) (σ i) (σ j) h1 h2 with hle | hle
    · exact (hcmp _ _).mpr (Or.inl (lt_of_le_of_ne hle hne))
    · exact (hcmp _ _).mpr (Or.inr (lt_of_le_of_ne hle hne.symm))

/-- `(9) → (8)`: any ordering avoiding both patterns of Figure 5 is a universal-in-component
elimination ordering. -/
theorem patterns_to_universalElimination [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} (hL : AvoidsTPGLeft G σ) (hR : AvoidsTPGRight G σ) :
    HasUniversalEliminationOrdering G := by
  refine ⟨σ, fun i j hij hreach ↦ ?_⟩
  rw [avoidsTPGLeft_iff] at hL
  rw [avoidsTPGRight_iff] at hR
  obtain ⟨p⟩ := hreach
  have hgen : ∀ {x y : {v : V | i ≤ σ.symm v}},
      (G.induce {v : V | i ≤ σ.symm v}).Walk x y →
      (x.val = σ i ∨ G.Adj (σ i) x.val) → (y.val = σ i ∨ G.Adj (σ i) y.val) := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons p q r hpq w' ih' =>
      intro hp
      apply ih'
      rcases hp with hp_eq | hp_adj
      · right; exact hp_eq ▸ hpq
      · by_cases hq_eq : q.val = σ i
        · exact Or.inl hq_eq
        · right
          have hip : i < σ.symm p.val := lt_of_le_of_ne p.property (fun h ↦
            hp_adj.ne (by simpa using congrArg σ h))
          have hiq : i < σ.symm q.val := lt_of_le_of_ne q.property (fun h ↦
            hq_eq (by simpa using (congrArg σ h).symm))
          have hpq' : G.Adj (σ (σ.symm p.val)) (σ (σ.symm q.val)) := by simpa using hpq
          rcases lt_trichotomy (σ.symm p.val) (σ.symm q.val) with hlt | heq | hgt
          · simpa using hL hip hlt (by simpa using hp_adj) hpq'
          · exact (hpq.ne (Subtype.ext (σ.symm.injective heq))).elim
          · simpa using hR hiq hgt (by simpa using hp_adj) hpq'.symm
  rcases hgen p (Or.inl rfl) with heq | hadj
  · exact (σ.injective.ne (ne_of_gt hij) heq).elim
  · exact hadj

/-- `(8) → (3)`: every graph with a universal-in-component elimination ordering is `(C₄, P₄)`-free.
-/
theorem universalElimination_to_isTriviallyPerfect [Fintype V] {G : SimpleGraph V}
    (h : HasUniversalEliminationOrdering G) : IsTriviallyPerfect G := by
  classical
  obtain ⟨σ, hσ⟩ := h
  refine ⟨⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ (fun x : Fin 4 ↦ σ.symm (f x))
      Finset.univ_nonempty
    let i := σ.symm (f m)
    have hmem : ∀ x : Fin 4, i ≤ σ.symm (f x) := fun x ↦ hm_min x (Finset.mem_univ x)
    let hom : cycleGraph 4 →g G.induce {v : V | i ≤ σ.symm v} :=
      { toFun := fun y ↦ ⟨f y, hmem y⟩
        map_rel' := fun hadj ↦ f.map_adj_iff.mpr hadj }
    have hconn : ∀ x : Fin 4, (G.induce {v : V | i ≤ σ.symm v}).Reachable
        ⟨f m, hmem m⟩ ⟨f x, hmem x⟩ := fun x ↦ by
      have hreach0 : ∀ y : Fin 4, (cycleGraph 4).Reachable 0 y := fun y ↦ by
        fin_cases y
        · exact Reachable.rfl
        · exact (show (cycleGraph 4).Adj 0 1 by decide).reachable
        · exact (show (cycleGraph 4).Adj 0 1 by decide).reachable.trans
            (show (cycleGraph 4).Adj 1 2 by decide).reachable
        · exact (show (cycleGraph 4).Adj 0 3 by decide).reachable
      obtain ⟨w⟩ := (hreach0 m).symm.trans (hreach0 x)
      exact ⟨w.map hom⟩
    let opp : Fin 4 := m + 2
    have hm_ne : opp ≠ m := by fin_cases m <;> decide
    have hm_nadj : ¬ (cycleGraph 4).Adj m opp := by fin_cases m <;> decide
    have hlt : i < σ.symm (f opp) := lt_of_le_of_ne (hmem opp) fun h ↦
      hm_ne (f.injective (σ.symm.injective h.symm))
    have hreach : (G.induce {v : V | i ≤ σ.symm v}).Reachable
        ⟨σ i, by simp⟩ ⟨σ (σ.symm (f opp)), by simp [le_of_lt hlt]⟩ := by
      have h1 : (⟨σ i, by simp⟩ : {v : V | i ≤ σ.symm v}) = ⟨f m, hmem m⟩ :=
        Subtype.ext (by simp [i])
      have h2 : (⟨σ (σ.symm (f opp)), by simp [le_of_lt hlt]⟩ : {v : V | i ≤ σ.symm v}) =
          ⟨f opp, hmem opp⟩ := Subtype.ext (by simp)
      rw [h1, h2]
      exact hconn opp
    have hadj : G.Adj (f m) (f opp) := by simpa [i] using hσ hlt hreach
    exact hm_nadj (f.map_adj_iff.mp hadj)
  · obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ (fun x : Fin 4 ↦ σ.symm (f x))
      Finset.univ_nonempty
    let i := σ.symm (f m)
    have hmem : ∀ x : Fin 4, i ≤ σ.symm (f x) := fun x ↦ hm_min x (Finset.mem_univ x)
    let hom : pathGraph 4 →g G.induce {v : V | i ≤ σ.symm v} :=
      { toFun := fun y ↦ ⟨f y, hmem y⟩
        map_rel' := fun hadj ↦ f.map_adj_iff.mpr hadj }
    have hconn : ∀ x : Fin 4, (G.induce {v : V | i ≤ σ.symm v}).Reachable
        ⟨f m, hmem m⟩ ⟨f x, hmem x⟩ := fun x ↦ by
      obtain ⟨w⟩ := preconnected_pathGraph 4 m x
      exact ⟨w.map hom⟩
    have hex_nadj : ∃ opp : Fin 4, opp ≠ m ∧ ¬ (pathGraph 4).Adj m opp := by
      fin_cases m
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    obtain ⟨opp, hm_ne, hm_nadj⟩ := hex_nadj
    have hlt : i < σ.symm (f opp) := lt_of_le_of_ne (hmem opp) fun h ↦
      hm_ne (f.injective (σ.symm.injective h.symm))
    have hreach : (G.induce {v : V | i ≤ σ.symm v}).Reachable
        ⟨σ i, by simp⟩ ⟨σ (σ.symm (f opp)), by simp [le_of_lt hlt]⟩ := by
      have h1 : (⟨σ i, by simp⟩ : {v : V | i ≤ σ.symm v}) = ⟨f m, hmem m⟩ :=
        Subtype.ext (by simp [i])
      have h2 : (⟨σ (σ.symm (f opp)), by simp [le_of_lt hlt]⟩ : {v : V | i ≤ σ.symm v}) =
          ⟨f opp, hmem opp⟩ := Subtype.ext (by simp)
      rw [h1, h2]
      exact hconn opp
    have hadj : G.Adj (f m) (f opp) := by simpa [i] using hσ hlt hreach
    exact hm_nadj (f.map_adj_iff.mp hadj)

private lemma maxIndepSize_le_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    maxIndepSize G ≤ k ↔ ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ k := by
  classical
  unfold maxIndepSize
  simp [Finset.sup_le_iff]

private lemma card_le_maxIndepSize_of_isIndepSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : S.card ≤ maxIndepSize G := by
  classical
  unfold maxIndepSize
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

private lemma exists_max_indepSet [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = maxIndepSize G := by
  classical
  have hne : (Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_max_image _ Finset.card hne
  refine ⟨S, (Finset.mem_filter.mp hS).2, le_antisymm ?_ ?_⟩
  · exact card_le_maxIndepSize_of_isIndepSet (Finset.mem_filter.mp hS).2
  · exact (maxIndepSize_le_iff G S.card).mpr fun T hT ↦
      hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)

private lemma maxIndepSize_le_of_iso [Fintype V] {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxIndepSize G ≤ maxIndepSize H := by
  classical
  rw [maxIndepSize_le_iff]
  intro S hIS
  have himg : H.IsIndepSet ((S.map e.toEmbedding.toEmbedding : Finset W) : Set W) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact hIS ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
  have hcard : S.card = (S.map e.toEmbedding.toEmbedding).card := by simp
  rw [hcard]
  exact card_le_maxIndepSize_of_isIndepSet himg

private lemma maxIndepSize_congr [Fintype V] {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxIndepSize G = maxIndepSize H :=
  le_antisymm (maxIndepSize_le_of_iso e) (maxIndepSize_le_of_iso e.symm)

private lemma card_maximalCliquesFinset_congr [Fintype V] {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.maximalCliquesFinset.card = H.maximalCliquesFinset.card := by
  classical
  refine Finset.card_bij (fun C _ ↦ C.image e) ?_ ?_ ?_
  · intro C hC
    rw [mem_maximalCliquesFinset_iff] at hC ⊢
    rw [Finset.coe_image]
    exact (e.maximal_isClique_image_iff).mpr hC
  · intro C₁ _ C₂ _ h
    ext v
    have := congrArg (fun S ↦ e v ∈ S) h
    simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right] at this
    exact iff_iff_eq.mpr this
  · intro D hD
    refine ⟨D.image e.symm, ?_, ?_⟩
    · rw [mem_maximalCliquesFinset_iff] at hD ⊢
      rw [Finset.coe_image]
      exact (e.symm.maximal_isClique_image_iff).mpr hD
    · ext w
      simp

/-- For any finite quasi-threshold graph, `maxIndepSize G = G.maximalCliquesFinset.card`. -/
private lemma isQuasiThreshold_maxIndepSize_eq_card_maximalCliques {V : Type u}
    {G : SimpleGraph V} (h : IsQuasiThreshold G) :
    ∀ [Fintype V], maxIndepSize G = G.maximalCliquesFinset.card ∧ 1 ≤ maxIndepSize G := by
  induction h with
  | @of_unique V _ G =>
    intro _
    classical
    have hα : maxIndepSize G = 1 := by
      apply le_antisymm
      · rw [maxIndepSize_le_iff]; intro S _
        calc S.card ≤ Fintype.card V := Finset.card_le_univ S
          _ = 1 := Fintype.card_unique
      · exact card_le_maxIndepSize_of_isIndepSet (S := {default}) (by simp)
    have hmc : G.maximalCliquesFinset = {Finset.univ} := by
      ext C
      rw [mem_maximalCliquesFinset_iff, Finset.mem_singleton,
        maximal_isClique_iff_forall_notMem_exists_not_adj]
      constructor
      · rintro ⟨_, hmax⟩
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        obtain ⟨y, hy, _⟩ := hmax x hx
        exact hx (Subsingleton.elim x y ▸ hy)
      · rintro rfl
        exact ⟨fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim,
          fun x hx ↦ (hx (Finset.mem_coe.mpr (Finset.mem_univ x))).elim⟩
    rw [hα, hmc, Finset.card_singleton]
    exact ⟨rfl, le_rfl⟩
  | @sum V W G H _ _ ihG ihH =>
    intro hFin
    classical
    have : Fintype V := Fintype.ofInjective (Sum.inl : V → V ⊕ W) Sum.inl_injective
    have : Fintype W := Fintype.ofInjective (Sum.inr : W → V ⊕ W) Sum.inr_injective
    obtain ⟨hG_eq, hG_pos⟩ := ihG
    obtain ⟨hH_eq, hH_pos⟩ := ihH
    have hα : maxIndepSize (G ⊕g H) = maxIndepSize G + maxIndepSize H := by
      apply le_antisymm
      · rw [maxIndepSize_le_iff]; intro S hIS
        let SL : Finset V := Finset.univ.filter (fun v ↦ Sum.inl v ∈ S)
        let SR : Finset W := Finset.univ.filter (fun w ↦ Sum.inr w ∈ S)
        have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
          exact Sum.inl_ne_inr h.symm
        have hcard : S.card = SL.card + SR.card := by
          have hunion : S = SL.image Sum.inl ∪ SR.image Sum.inr := by
            ext x; cases x <;> simp [SL, SR]
          rw [hunion, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
        have hISL : G.IsIndepSet (SL : Set V) := fun a ha b hb hab hadj ↦
          hIS (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            (fun h ↦ hab (Sum.inl.inj h)) hadj
        have hISR : H.IsIndepSet (SR : Set W) := fun a ha b hb hab hadj ↦
          hIS (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            (fun h ↦ hab (Sum.inr.inj h)) hadj
        rw [hcard]
        exact add_le_add (card_le_maxIndepSize_of_isIndepSet hISL)
          (card_le_maxIndepSize_of_isIndepSet hISR)
      · obtain ⟨SL, hSL_mem, hSL_card⟩ := exists_max_indepSet G
        obtain ⟨SR, hSR_mem, hSR_card⟩ := exists_max_indepSet H
        let S : Finset (V ⊕ W) := SL.image Sum.inl ∪ SR.image Sum.inr
        have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
          exact Sum.inl_ne_inr h.symm
        have hIS : (G ⊕g H).IsIndepSet (S : Set (V ⊕ W)) := by
          intro x hx y hy hxy hadj
          simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
            Finset.mem_coe] at hx hy
          rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
          · exact hSL_mem ha hb (fun h ↦ hxy (congrArg Sum.inl h)) hadj
          · exact SimpleGraph.not_adj_sum_inl_inr a b hadj
          · exact SimpleGraph.not_adj_sum_inl_inr b a hadj.symm
          · exact hSR_mem ha hb (fun h ↦ hxy (congrArg Sum.inr h)) hadj
        have hcard : S.card = maxIndepSize G + maxIndepSize H := by
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective, hSL_card, hSR_card]
        rw [← hcard]
        exact card_le_maxIndepSize_of_isIndepSet hIS
    have hmc : (G ⊕g H).maximalCliquesFinset.card =
        G.maximalCliquesFinset.card + H.maximalCliquesFinset.card := by
      have hneG : Nonempty V := by
        obtain ⟨S, _, hSc⟩ := exists_max_indepSet G
        obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact ⟨v⟩
      have hneH : Nonempty W := by
        obtain ⟨S, _, hSc⟩ := exists_max_indepSet H
        obtain ⟨w, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact ⟨w⟩
      have hset : (G ⊕g H).maximalCliquesFinset =
          G.maximalCliquesFinset.image (fun C ↦ C.image Sum.inl) ∪
          H.maximalCliquesFinset.image (fun C ↦ C.image Sum.inr) := by
        ext K
        simp only [mem_maximalCliquesFinset_iff, Finset.mem_union, Finset.mem_image,
          maximal_isClique_iff_forall_notMem_exists_not_adj]
        constructor
        · rintro ⟨hKcl, hKmax⟩
          have hKne : K.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
            obtain ⟨v₀⟩ := hneG
            obtain ⟨y, hy, _⟩ := hKmax (.inl v₀) (by simp); simp at hy
          obtain ⟨x₀, hx₀⟩ := hKne
          cases x₀ with
          | inl v₀ =>
            left
            have hall_inl : ∀ x ∈ K, ∃ v : V, x = .inl v := fun x hx ↦ by
              cases x with
              | inl v => exact ⟨v, rfl⟩
              | inr w => exact (SimpleGraph.not_adj_sum_inl_inr v₀ w
                  (hKcl hx₀ hx Sum.inl_ne_inr)).elim
            let C : Finset V := Finset.univ.filter (fun v ↦ Sum.inl v ∈ K)
            have hCeq : C.image Sum.inl = K := by
              ext x; simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ hv,
                fun hx ↦ by obtain ⟨v, rfl⟩ := hall_inl x hx; exact ⟨v, hx, rfl⟩⟩
            refine ⟨C, ⟨fun a ha b hb hab ↦ hKcl (Finset.mem_filter.mp ha).2
              (Finset.mem_filter.mp hb).2 (fun h ↦ hab (Sum.inl.inj h)), fun v hv ↦ ?_⟩, hCeq⟩
            obtain ⟨y, hyK, hnadj⟩ := hKmax (.inl v)
              (fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            obtain ⟨u, rfl⟩ := hall_inl y hyK
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK⟩, hnadj⟩
          | inr w₀ =>
            right
            have hall_inr : ∀ x ∈ K, ∃ w : W, x = .inr w := fun x hx ↦ by
              cases x with
              | inl v => exact (SimpleGraph.not_adj_sum_inl_inr v w₀
                  (hKcl hx₀ hx Sum.inr_ne_inl).symm).elim
              | inr w => exact ⟨w, rfl⟩
            let C : Finset W := Finset.univ.filter (fun w ↦ Sum.inr w ∈ K)
            have hCeq : C.image Sum.inr = K := by
              ext x; simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hw,
                fun hx ↦ by obtain ⟨w, rfl⟩ := hall_inr x hx; exact ⟨w, hx, rfl⟩⟩
            refine ⟨C, ⟨fun a ha b hb hab ↦ hKcl (Finset.mem_filter.mp ha).2
              (Finset.mem_filter.mp hb).2 (fun h ↦ hab (Sum.inr.inj h)), fun w hw ↦ ?_⟩, hCeq⟩
            obtain ⟨y, hyK, hnadj⟩ := hKmax (.inr w)
              (fun h ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            obtain ⟨u, rfl⟩ := hall_inr y hyK
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK⟩, hnadj⟩
        · rintro (⟨C, ⟨hCcl, hCmax⟩, rfl⟩ | ⟨C, ⟨hCcl, hCmax⟩, rfl⟩)
          · have hCne : C.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
              obtain ⟨v₀⟩ := hneG; obtain ⟨y, hy, _⟩ := hCmax v₀ (by simp); simp at hy
            refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
            · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
              rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
              exact hCcl ha hb (fun h ↦ hxy (congrArg Sum.inl h))
            · cases x with
              | inl v =>
                obtain ⟨u, hu, hnadj⟩ := hCmax v (fun h ↦ hx (Finset.mem_image_of_mem Sum.inl h))
                exact ⟨.inl u, Finset.mem_image_of_mem Sum.inl hu, hnadj⟩
              | inr w =>
                obtain ⟨u, hu⟩ := hCne
                exact ⟨.inl u, Finset.mem_image_of_mem Sum.inl hu,
                  fun h ↦ SimpleGraph.not_adj_sum_inl_inr u w h.symm⟩
          · have hCne : C.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
              obtain ⟨w₀⟩ := hneH; obtain ⟨y, hy, _⟩ := hCmax w₀ (by simp); simp at hy
            refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
            · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
              rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
              exact hCcl ha hb (fun h ↦ hxy (congrArg Sum.inr h))
            · cases x with
              | inl v =>
                obtain ⟨u, hu⟩ := hCne
                exact ⟨.inr u, Finset.mem_image_of_mem Sum.inr hu,
                  SimpleGraph.not_adj_sum_inl_inr v u⟩
              | inr w =>
                obtain ⟨u, hu, hnadj⟩ := hCmax w (fun h ↦ hx (Finset.mem_image_of_mem Sum.inr h))
                exact ⟨.inr u, Finset.mem_image_of_mem Sum.inr hu, hnadj⟩
      have hdisj : Disjoint
          (G.maximalCliquesFinset.image (fun C ↦ C.image Sum.inl))
          (H.maximalCliquesFinset.image (fun C ↦ C.image Sum.inr)) := by
        rw [Finset.disjoint_left]
        intro K hK1 hK2
        rcases Finset.mem_image.mp hK1 with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp hK2 with ⟨C₂, _, heq⟩
        have hC₁ne : C₁.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
          obtain ⟨v₀⟩ := hneG
          obtain ⟨y, hy, _⟩ := (maximal_isClique_iff_forall_notMem_exists_not_adj.mp
            (mem_maximalCliquesFinset_iff.mp hC₁)).2 v₀ (by simp)
          simp at hy
        obtain ⟨v, hv⟩ := hC₁ne
        have : Sum.inl v ∈ C₂.image Sum.inr := heq ▸ Finset.mem_image_of_mem Sum.inl hv
        rcases Finset.mem_image.mp this with ⟨_, _, hw⟩
        exact Sum.inr_ne_inl hw
      rw [hset, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun A B h ↦ by
          ext v; have := congrArg (fun S ↦ Sum.inl v ∈ S) h; simpa using this),
        Finset.card_image_of_injective _ (fun A B h ↦ by
          ext w; have := congrArg (fun S ↦ Sum.inr w ∈ S) h; simpa using this)]
    omega
  | @addUniversal V W _ G H _ ihG =>
    intro hFin
    classical
    have : Fintype V := Fintype.ofInjective (Sum.inl : V → V ⊕ W) Sum.inl_injective
    obtain ⟨hG_eq, hG_pos⟩ := ihG
    have hα : maxIndepSize (G.join H) = maxIndepSize G := by
      apply le_antisymm
      · rw [maxIndepSize_le_iff]; intro S hIS
        by_cases hhasW : ∃ w : W, Sum.inr w ∈ S
        · obtain ⟨w₀, hw₀⟩ := hhasW
          have hsub : S ⊆ {Sum.inr w₀} := fun x hx ↦ by
            rw [Finset.mem_singleton]
            cases x with
            | inl v => exact (hIS hx hw₀ Sum.inl_ne_inr (SimpleGraph.join_adj_inl_inr v w₀)).elim
            | inr w => exact congrArg Sum.inr (Subsingleton.elim w w₀)
          have hle1 : S.card ≤ 1 := by simpa using Finset.card_le_card hsub
          omega
        · push Not at hhasW
          let SL : Finset V := Finset.univ.filter (fun v ↦ Sum.inl v ∈ S)
          have hcard : S.card = SL.card := by
            have heq : SL.image Sum.inl = S := by
              ext x; cases x with
              | inl v => simp [SL]
              | inr w => simp [hhasW w]
            rw [← heq, Finset.card_image_of_injective _ Sum.inl_injective]
          have hISL : G.IsIndepSet (SL : Set V) := fun a ha b hb hab hadj ↦
            hIS (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
              (fun h ↦ hab (Sum.inl.inj h)) hadj
          rw [hcard]
          exact card_le_maxIndepSize_of_isIndepSet hISL
      · rw [maxIndepSize_le_iff]; intro S hIS
        have hIS' : (G.join H).IsIndepSet ((S.image Sum.inl : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
          intro x hx y hy hxy hadj
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
          rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
          exact hIS ha hb (fun h ↦ hxy (congrArg Sum.inl h)) hadj
        have hcard : (S.image (Sum.inl : V → V ⊕ W)).card = S.card :=
          Finset.card_image_of_injective _ Sum.inl_injective
        rw [← hcard]
        exact card_le_maxIndepSize_of_isIndepSet hIS'
    have hmc : (G.join H).maximalCliquesFinset.card = G.maximalCliquesFinset.card := by
      refine Finset.card_bij (fun K _ ↦ Finset.univ.filter (fun v : V ↦ Sum.inl v ∈ K))
        ?_ ?_ ?_
      · intro K hK
        rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj] at hK ⊢
        refine ⟨fun a ha b hb hab ↦ hK.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (fun h ↦ hab (Sum.inl.inj h)), fun v hv ↦ ?_⟩
        obtain ⟨y, hyK, hnadj⟩ := hK.2 (.inl v)
          (fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        cases y with
        | inl u => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK⟩, hnadj⟩
        | inr w => exact (hnadj (SimpleGraph.join_adj_inl_inr v w)).elim
      · intro K₁ hK₁ K₂ hK₂ heq
        have hw_mem : ∀ K ∈ (G.join H).maximalCliquesFinset, ∀ w : W, Sum.inr w ∈ K := by
          intro K hK w
          by_contra hnw
          obtain ⟨y, hyK, hnadj⟩ :=
            (maximal_isClique_iff_forall_notMem_exists_not_adj.mp
              (mem_maximalCliquesFinset_iff.mp hK)).2 (.inr w) hnw
          cases y with
          | inl v => exact hnadj (SimpleGraph.join_adj_inr_inl w v)
          | inr w' => exact hnw (Subsingleton.elim w w' ▸ hyK)
        ext x
        cases x with
        | inl v =>
          have := congrArg (fun S ↦ v ∈ S) heq
          simpa using this
        | inr w => simp [hw_mem K₁ hK₁ w, hw_mem K₂ hK₂ w]
      · intro C hC
        let K : Finset (V ⊕ W) := insert (.inr default) (C.image Sum.inl)
        refine ⟨K, ?_, by ext v; simp [K]⟩
        rw [mem_maximalCliquesFinset_iff,
          maximal_isClique_iff_forall_notMem_exists_not_adj] at hC ⊢
        refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
        · simp only [K, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
            Finset.mem_coe] at hx hy
          rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
          · exact (hxy rfl).elim
          · exact SimpleGraph.join_adj_inr_inl default b
          · exact SimpleGraph.join_adj_inl_inr a default
          · exact hC.1 ha hb (fun h ↦ hxy (congrArg Sum.inl h))
        · cases x with
          | inl v =>
            obtain ⟨u, hu, hnadj⟩ := hC.2 v
              (fun h ↦ hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Sum.inl h)))
            exact ⟨.inl u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Sum.inl hu), hnadj⟩
          | inr w =>
            exact (hx (Subsingleton.elim w default ▸ Finset.mem_insert_self ..)).elim
    omega
  | @of_iso V W G H e _ ihG =>
    intro hFin
    have : Fintype V := Fintype.ofEquiv W e.symm.toEquiv
    obtain ⟨hG_eq, hG_pos⟩ := ihG
    rw [← maxIndepSize_congr e, ← card_maximalCliquesFinset_congr e]
    exact ⟨hG_eq, hG_pos⟩

/-- Helper: any independent set of a graph on `Fin 4` containing edges `0~1` and `2~3` has
cardinality at most `2`. -/
private lemma maxIndepSize_le_two_of_two_edges (H : SimpleGraph (Fin 4))
    (h01 : H.Adj 0 1) (h23 : H.Adj 2 3) : maxIndepSize H ≤ 2 := by
  rw [maxIndepSize_le_iff]
  intro S hIS
  have hpart : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) := by ext x; fin_cases x <;> simp
  have hc1 : (S ∩ {0, 1}).card ≤ 1 := by
    by_contra hgt
    have h2 : (S ∩ {0, 1}).card = 2 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := {0, 1}))
      simp at this; omega
    have heq : S ∩ {0, 1} = {0, 1} := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by simp [h2])
    have h0 : (0 : Fin 4) ∈ S := by
      have hm : (0 : Fin 4) ∈ S ∩ {0, 1} := by rw [heq]; decide
      exact (Finset.mem_inter.mp hm).1
    have h1 : (1 : Fin 4) ∈ S := by
      have hm : (1 : Fin 4) ∈ S ∩ {0, 1} := by rw [heq]; decide
      exact (Finset.mem_inter.mp hm).1
    exact hIS h0 h1 (by decide) h01
  have hc2 : (S ∩ {2, 3}).card ≤ 1 := by
    by_contra hgt
    have h2 : (S ∩ {2, 3}).card = 2 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := {2, 3}))
      simp at this; omega
    have heq : S ∩ {2, 3} = {2, 3} := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by simp [h2])
    have h2m : (2 : Fin 4) ∈ S := by
      have hm : (2 : Fin 4) ∈ S ∩ {2, 3} := by rw [heq]; decide
      exact (Finset.mem_inter.mp hm).1
    have h3m : (3 : Fin 4) ∈ S := by
      have hm : (3 : Fin 4) ∈ S ∩ {2, 3} := by rw [heq]; decide
      exact (Finset.mem_inter.mp hm).1
    exact hIS h2m h3m (by decide) h23
  calc S.card = ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})).card := congrArg Finset.card hpart
    _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- `(1) → (3)`: neither `C₄` nor `P₄` satisfies Golumbic's `α = # maximal cliques` condition. -/
private lemma golumbic_to_isTriviallyPerfect [Fintype V] {G : SimpleGraph V}
    (h : SatisfiesGolumbicCondition G) : IsTriviallyPerfect G := by
  classical
  have hC4 : maxIndepSize (cycleGraph 4) ≠ (cycleGraph 4).maximalCliquesFinset.card := by
    have hα : maxIndepSize (cycleGraph 4) ≤ 2 :=
      maxIndepSize_le_two_of_two_edges (cycleGraph 4) (by decide) (by decide)
    have hmc : 4 ≤ (cycleGraph 4).maximalCliquesFinset.card := by
      let edges : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
      have hsub : edges ⊆ (cycleGraph 4).maximalCliquesFinset := by
        intro C hC
        rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
        simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl | rfl
        · refine ⟨fun a ha b hb hab ↦ by revert a b ha hb hab; decide, fun x hx ↦ ?_⟩
          fin_cases x <;> simp at hx
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        · refine ⟨fun a ha b hb hab ↦ by revert a b ha hb hab; decide, fun x hx ↦ ?_⟩
          fin_cases x <;> simp at hx
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        · refine ⟨fun a ha b hb hab ↦ by revert a b ha hb hab; decide, fun x hx ↦ ?_⟩
          fin_cases x <;> simp at hx
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨3, by decide, by decide⟩
        · refine ⟨fun a ha b hb hab ↦ by revert a b ha hb hab; decide, fun x hx ↦ ?_⟩
          fin_cases x <;> simp at hx
          · exact ⟨3, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
      have hcard : edges.card = 4 := by decide
      have := Finset.card_le_card hsub
      omega
    omega
  have hP4 : maxIndepSize (pathGraph 4) ≠ (pathGraph 4).maximalCliquesFinset.card := by
    have hα : maxIndepSize (pathGraph 4) ≤ 2 :=
      maxIndepSize_le_two_of_two_edges (pathGraph 4) (by decide) (by decide)
    have hmc : 3 ≤ (pathGraph 4).maximalCliquesFinset.card := by
      let edges : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}}
      have hsub : edges ⊆ (pathGraph 4).maximalCliquesFinset := by
        intro C hC
        rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
        simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · refine ⟨fun a ha b hb hab ↦ by revert a b ha hb hab; decide, fun x hx ↦ ?_⟩
          fin_cases x <;> simp at hx
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
        · refine ⟨fun a ha b hb hab ↦ by revert a b ha hb hab; decide, fun x hx ↦ ?_⟩
          fin_cases x <;> simp at hx
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        · refine ⟨fun a ha b hb hab ↦ by revert a b ha hb hab; decide, fun x hx ↦ ?_⟩
          fin_cases x <;> simp at hx
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨3, by decide, by decide⟩
      have hcard : edges.card = 3 := by decide
      have := Finset.card_le_card hsub
      omega
    omega
  unfold SatisfiesGolumbicCondition at h
  refine ⟨⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · let e : cycleGraph 4 ≃g G.induce (Set.range f) :=
      { toEquiv := Equiv.ofInjective f f.injective
        map_rel_iff' := fun {a b} ↦ f.map_adj_iff }
    have heq := h (Set.range f) ⟨f 0, 0, rfl⟩
    exact hC4 (by
      rw [maxIndepSize_congr e, card_maximalCliquesFinset_congr e]
      convert heq)
  · let e : pathGraph 4 ≃g G.induce (Set.range f) :=
      { toEquiv := Equiv.ofInjective f f.injective
        map_rel_iff' := fun {a b} ↦ f.map_adj_iff }
    have heq := h (Set.range f) ⟨f 0, 0, rfl⟩
    exact hP4 (by
      rw [maxIndepSize_congr e, card_maximalCliquesFinset_congr e]
      convert heq)

/-- **Theorem 2** (`main.tex:393-408`, Golumbic 1978, Wolk 1962, Yan–Chen–Chang 1996,
Feuilloley–Habib 2021): all nine characterizations of trivially perfect graphs are equivalent
on any finite nonempty vertex type. -/
theorem tfae_isTriviallyPerfect {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    List.TFAE [
      SatisfiesGolumbicCondition G,
      IsQuasiThreshold G,
      IsTriviallyPerfect G,
      IsTreePosetComparability G,
      IsNestedIntervalGraph G,
      G.IsCograph ∧ IsIntervalGraph G,
      G.IsCograph ∧ G.IsChordal,
      HasUniversalEliminationOrdering G,
      ∃ σ : Fin (Fintype.card V) ≃ V, AvoidsTPGLeft G σ ∧ AvoidsTPGRight G σ
    ] := by
  tfae_have 1 → 3 := golumbic_to_isTriviallyPerfect
  tfae_have 3 → 2 := isQuasiThreshold_of_isTriviallyPerfect_aux (Fintype.card V) G rfl
  tfae_have 2 → 4 := isQuasiThreshold_to_treePoset
  tfae_have 4 → 9 := isTreePosetComparability_to_patterns
  tfae_have 9 → 8 := fun ⟨_, hL, hR⟩ ↦ patterns_to_universalElimination hL hR
  tfae_have 8 → 3 := universalElimination_to_isTriviallyPerfect
  tfae_have 2 → 5 := fun h ↦ by
    obtain ⟨l, r, hbd, hadj, hnest⟩ := isQuasiThreshold_to_nestedInterval_unit h
    exact ⟨l, r, fun v ↦ (hbd v).2.1, hadj, hnest⟩
  tfae_have 5 → 6 := isNestedIntervalGraph_to_cograph_and_interval
  tfae_have 6 → 7 := fun ⟨hco, hint⟩ ↦ ⟨hco, hint.isChordal⟩
  tfae_have 7 → 3 := fun ⟨hco, hch⟩ ↦
    ⟨(isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch) 4 (by omega), hco⟩
  tfae_have 3 → 1 := fun hTP ↦ by
    unfold SatisfiesGolumbicCondition
    intro S hSne
    have : Nonempty S := hSne.to_subtype
    classical
    have hQT : IsQuasiThreshold (G.induce S) :=
      isQuasiThreshold_of_isTriviallyPerfect_aux (Fintype.card S) (G.induce S) rfl (hTP.induce S)
    exact (isQuasiThreshold_maxIndepSize_eq_card_maximalCliques hQT).1
  tfae_finish

end IntervalAndTheorem2

end Papers.arxiv_2605_02387
