module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Gwenaël Joret, Piotr
   Micek, Martin Milanič, Michał Pilipczuk, "Tree decompositions whose trees are subgraphs: An
   application of Simon's factorization", arXiv:2602.24270 (v1),
   https://arxiv.org/abs/2602.24270. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.SimonFactorization
public import Papers.arxiv_2602_24270.Abstraction
public import Papers.arxiv_2602_24270.ForestDecomposition
public import Papers.arxiv_2602_24270.TechnicalLemma

/-!
# Spanning Tree Decompositions from Bounded Pathwidth

Proves the main theorem of Bourneuf, Joret, Micek, Milanič, and Pilipczuk
(`arXiv:2602.24270v1`): there exists `mainWidthBound : ℕ → ℕ` (`f(k) = 9 k · |𝒜_k| - 1`) such
that every finite connected graph `G` with `G.HasPathwidthLe (k - 1)` (when `1 ≤ k`, i.e., pathwidth
`< k`) admits a tree decomposition `(T, W)` of width at most `mainWidthBound k` where `T` is a
spanning tree of `G` (`T ≤ G ∧ T.IsTree`) and every vertex belongs to its own bag (`∀ v, v ∈ W v`),
under standard Lean axioms.

Also constructs a concrete non-degenerate intended-domain witness on `pathGraph 4` (`k = 2`),
showing `G.Connected`, `G.HasPathwidthLe 1`, `¬ G.HasPathwidthLe 0`, and that `mainWidthBound 2`
witnesses a spanning tree decomposition of `pathGraph 4` where every vertex belongs to its own bag.

## Main declarations

* `Papers.arxiv_2602_24270.mainWidthBound`
* `Papers.arxiv_2602_24270.pathSubInterfaceGraph`
* `Papers.arxiv_2602_24270.isCompatibleSeq_pathSubInterfaceGraph`
* `Papers.arxiv_2602_24270.foldGlue_pathSubInterfaceGraph`
* `Papers.arxiv_2602_24270.exists_spanning_isTreeDecompositionOfWidthLe_of_hasPathwidthLe`
* `Papers.arxiv_2602_24270.exists_bound_forall_connected_pathwidth_lt`
* `Papers.arxiv_2602_24270.exists_intended_domain_witness_pathGraph_four`

## Source correspondence

`main.tex` (`arXiv:2602.24270v1`): `\label{thm:main_intro}`
(Section 1 and Section 3.3 proof using nice path decompositions, the interval bag-clique supergraph,
compatible ambient basic interface graphs, Simon's Factorization Forest
Theorem `\label{th:simon-factorization}`, and `\label{lemma:connected}`).

## Formalization Notes

See `README.md#formalization-notes` for intermediate boundary-gluing notes in
`\label{lem:technical}`. The main theorem `\label{thm:main_intro}` and its reduction proof hold
unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_24270

open SimpleGraph

/-- Bounding function `f(k) = 9 k · |𝒜_k| - 1` appearing in the main theorem. -/
noncomputable def mainWidthBound (k : ℕ) : ℕ :=
  9 * k * Fintype.card (Abstraction k) - 1

/-- Definitional expansion of `mainWidthBound`. -/
theorem mainWidthBound_def (k : ℕ) :
    mainWidthBound k = 9 * k * Fintype.card (Abstraction k) - 1 := by rfl

/-- Evaluation lemma for `mainWidthBound`. -/
@[simp, grind =] theorem mainWidthBound_eq (k : ℕ) :
    mainWidthBound k = 9 * k * Fintype.card (Abstraction k) - 1 := by rfl

private lemma injOn_of_subset_injOn {α β : Type*} {f : α → β} {s t : Set α}
    (hs : Set.InjOn f s) (hts : t ⊆ s) : Set.InjOn f t :=
  hs.mono hts

/-- The basic ambient `k`-interface graph `𝔾_i` associated to bag `W i` of a nice path
decomposition (`m` bags, `1 ≤ i + 1 ≤ m`) with bag-injective coloring `φ : V → Fin k`:
`verts = W i`, `graph` has edges of `G` inside `W i`, `leftSet = W i` for `i > 0` (`∅` for
`i = 0`), and `rightSet = W i` for `i + 1 < m` (`∅` for `i + 1 = m`). -/
def pathSubInterfaceGraph {V : Type*} (G : SimpleGraph V) {m k : ℕ} (W : Fin m → Set V)
    (φ : V → Fin k) (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) (i : Fin m) :
    SubInterfaceGraph k V where
  verts := W i
  graph :=
    { Adj := fun u v ↦ u ∈ W i ∧ v ∈ W i ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ G.loopless.irrefl _ hadj⟩ }
  adj_mem_verts _ _ h := ⟨h.1, h.2.1⟩
  label x := φ x.1
  leftSet := if i.1 = 0 then ∅ else W i
  rightSet := if i.1 + 1 < m then W i else ∅
  leftSet_subset := by split_ifs <;> simp
  rightSet_subset := by split_ifs <;> simp
  injOn_leftSet u hu v hv hlbl := by
    split_ifs at hu hv
    · exact (Set.notMem_empty u hu).elim
    · exact hφ i hu hv hlbl
  injOn_rightSet u hu v hv hlbl := by
    split_ifs at hu hv
    · exact hφ i hu hv hlbl
    · exact (Set.notMem_empty u hu).elim

@[simp, grind =] theorem pathSubInterfaceGraph_verts {V : Type*} (G : SimpleGraph V)
    {m k : ℕ} (W : Fin m → Set V) (φ : V → Fin k)
    (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) (i : Fin m) :
    (pathSubInterfaceGraph G W φ hφ i).verts = W i := by
  rw [pathSubInterfaceGraph]

@[simp, grind =] theorem pathSubInterfaceGraph_adj {V : Type*} {G : SimpleGraph V}
    {m k : ℕ} {W : Fin m → Set V} {φ : V → Fin k}
    {hφ : ∀ i : Fin m, Set.InjOn φ (W i)} {i : Fin m} {u v : V} :
    (pathSubInterfaceGraph G W φ hφ i).graph.Adj u v ↔ u ∈ W i ∧ v ∈ W i ∧ G.Adj u v := by
  rw [pathSubInterfaceGraph]

@[simp, grind =] theorem pathSubInterfaceGraph_label {V : Type*} (G : SimpleGraph V)
    {m k : ℕ} (W : Fin m → Set V) (φ : V → Fin k)
    (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) (i : Fin m)
    (x : (pathSubInterfaceGraph G W φ hφ i).verts) :
    (pathSubInterfaceGraph G W φ hφ i).label x = φ x.1 := by
  dsimp only [pathSubInterfaceGraph]

@[simp, grind =] theorem pathSubInterfaceGraph_leftSet {V : Type*} (G : SimpleGraph V)
    {m k : ℕ} (W : Fin m → Set V) (φ : V → Fin k)
    (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) (i : Fin m) :
    (pathSubInterfaceGraph G W φ hφ i).leftSet = if i.1 = 0 then ∅ else W i := by
  rw [pathSubInterfaceGraph]

@[simp, grind =] theorem pathSubInterfaceGraph_rightSet {V : Type*} (G : SimpleGraph V)
    {m k : ℕ} (W : Fin m → Set V) (φ : V → Fin k)
    (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) (i : Fin m) :
    (pathSubInterfaceGraph G W φ hφ i).rightSet = if i.1 + 1 < m then W i else ∅ := by
  rw [pathSubInterfaceGraph]

/-- Each `pathSubInterfaceGraph G W φ hφ i` is basic (`leftSet ∪ rightSet = verts`) when `2 ≤ m`. -/
theorem isBasic_pathSubInterfaceGraph {V : Type*} (G : SimpleGraph V) {m k : ℕ}
    (hm : 2 ≤ m) (W : Fin m → Set V) (φ : V → Fin k)
    (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) (i : Fin m) :
    (pathSubInterfaceGraph G W φ hφ i).toInterfaceGraph.IsBasic := by
  rw [InterfaceGraph.isBasic_iff, Set.eq_univ_iff_forall]
  rintro ⟨u, hu⟩
  simp only [Set.mem_union, SubInterfaceGraph.mem_toInterfaceGraph_leftSet,
    SubInterfaceGraph.mem_toInterfaceGraph_rightSet, pathSubInterfaceGraph_leftSet,
    pathSubInterfaceGraph_rightSet]
  rw [pathSubInterfaceGraph_verts] at hu
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · right; rw [ite_eq_left_iff.mpr (by omega)]; exact hu
  · left; rw [ite_eq_right_iff.mpr (by omega)]; exact hu

/-- The sequence `i ↦ pathSubInterfaceGraph G W φ hφ i` induced by a nice path decomposition
with a bag-injective coloring `φ` is compatible. -/
theorem isCompatibleSeq_pathSubInterfaceGraph {V : Type*} (G : SimpleGraph V) {m k : ℕ}
    (W : Fin m → Set V) (hW : IsNicePathDecomposition G W)
    (φ : V → Fin k) (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) :
    IsCompatibleSeq (pathSubInterfaceGraph G W φ hφ) := by
  classical
  rw [isCompatibleSeq_iff]
  refine ⟨fun i hi ↦ ?_, fun i j l hij hjl ↦ ?_⟩
  · let i0 : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i1 : Fin m := ⟨i + 1, hi⟩
    have hR : (pathSubInterfaceGraph G W φ hφ i0).rightSet = W i0 := by
      rw [pathSubInterfaceGraph_rightSet, ite_eq_left_iff.mpr (by dsimp [i0]; omega)]
    have hL : (pathSubInterfaceGraph G W φ hφ i1).leftSet = W i1 := by
      rw [pathSubInterfaceGraph_leftSet, ite_eq_right_iff.mpr (by dsimp [i1]; omega)]
    have hsub := subset_or_subset_of_isNicePathDecomposition hW hi
    have hJ :
        (pathSubInterfaceGraph G W φ hφ i0).labelImage
          (pathSubInterfaceGraph G W φ hφ i0).rightSet ∩
        (pathSubInterfaceGraph G W φ hφ i1).labelImage
          (pathSubInterfaceGraph G W φ hφ i1).leftSet = φ '' (W i0 ∩ W i1) := by
      ext α
      simp only [SubInterfaceGraph.mem_labelImage_iff, Set.mem_inter_iff, Set.mem_image, hR, hL,
        pathSubInterfaceGraph_verts, pathSubInterfaceGraph_label]
      refine ⟨?_, fun ⟨u, ⟨hu0, hu1⟩, hα⟩ ↦
        ⟨⟨u, hu0, hu0, hα⟩, ⟨u, hu1, hu1, hα⟩⟩⟩
      rintro ⟨⟨u, hu0, _, rfl⟩, ⟨v, hv1, _, hvu⟩⟩
      rcases hsub with h01 | h10
      · have huv : u = v := hφ i1 (h01 hu0) hv1 hvu.symm
        exact ⟨u, ⟨hu0, huv ▸ hv1⟩, rfl⟩
      · have huv : u = v := hφ i0 hu0 (h10 hv1) hvu.symm
        exact ⟨v, ⟨huv ▸ hu0, hv1⟩, hvu⟩
    rw [areCompatible_iff]; dsimp only
    rw [hJ, hR, hL]
    refine ⟨?_, ?_, fun u h₁ h₂ ↦ by simp only [pathSubInterfaceGraph_label]⟩
    · ext u
      simp only [Set.mem_inter_iff, Set.mem_sep_iff, Set.mem_image, pathSubInterfaceGraph_verts,
        pathSubInterfaceGraph_label]
      refine ⟨fun ⟨hu0, hu1⟩ ↦ ⟨hu0, hu0, u, ⟨hu0, hu1⟩, rfl⟩, ?_⟩
      rintro ⟨hu0, _, w, ⟨hw0, hw1⟩, hwu⟩
      obtain rfl : w = u := hφ i0 hw0 hu0 hwu
      exact ⟨hu0, hw1⟩
    · ext u
      simp only [Set.mem_inter_iff, Set.mem_sep_iff, Set.mem_image, pathSubInterfaceGraph_verts,
        pathSubInterfaceGraph_label]
      refine ⟨fun ⟨hu0, hu1⟩ ↦ ⟨hu1, hu1, u, ⟨hu0, hu1⟩, rfl⟩, ?_⟩
      rintro ⟨hu1, _, w, ⟨hw0, hw1⟩, hwu⟩
      obtain rfl : w = u := hφ i1 hw1 hu1 hwu
      exact ⟨hw0, hu1⟩
  · simp only [pathSubInterfaceGraph_verts]
    exact hW.isPathDecomposition.inter_subset_of_le (le_of_lt hij) (le_of_lt hjl)

/-- Gluing the compatible sequence `pathSubInterfaceGraph G W φ hφ` recovers `(G, φ, ∅, ∅)`
inside `SubInterfaceGraph k V`. -/
theorem foldGlue_pathSubInterfaceGraph {V : Type*} (G : SimpleGraph V) {m k : ℕ}
    (hm : 2 ≤ m) (W : Fin m → Set V) (hW : IsNicePathDecomposition G W)
    (φ : V → Fin k) (hφ : ∀ i : Fin m, Set.InjOn φ (W i)) :
    let hcomp := isCompatibleSeq_pathSubInterfaceGraph G W hW φ hφ
    let 𝔾_all := foldGlue (pathSubInterfaceGraph G W φ hφ) (by omega) hcomp
    𝔾_all.verts = Set.univ ∧ 𝔾_all.graph = G ∧ 𝔾_all.leftSet = ∅ ∧ 𝔾_all.rightSet = ∅ := by
  intro hcomp 𝔾_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [foldGlue_verts]; ext u
    simp only [Set.mem_iUnion, pathSubInterfaceGraph_verts, Set.mem_univ, iff_true]
    exact hW.isPathDecomposition.exists_mem_of_vertex u
  · ext u v
    rw [foldGlue_graph_adj]
    refine ⟨fun ⟨i, hadj⟩ ↦ ((pathSubInterfaceGraph_adj).mp hadj).2.2, fun hadj ↦ ?_⟩
    obtain ⟨i, hu, hv⟩ := hW.isPathDecomposition.exists_bag_of_adj hadj
    exact ⟨i, pathSubInterfaceGraph_adj.mpr ⟨hu, hv, hadj⟩⟩
  · rw [foldGlue_leftSet, pathSubInterfaceGraph_leftSet]; simp
  · rw [foldGlue_rightSet, pathSubInterfaceGraph_rightSet]
    rw [ite_eq_right_iff.mpr (by dsimp; omega)]

/-- Main theorem (pathwidth `< k` form, `1 ≤ k`): for every finite connected graph `G` with
`G.HasPathwidthLe (k - 1)`, `G` admits a tree decomposition `(T, W)` of width at most
`mainWidthBound k = 9 k · |𝒜_k| - 1` such that `T` is a spanning tree of `G` (`T ≤ G ∧ T.IsTree`)
and every vertex belongs to its own bag (`∀ v, v ∈ W v`). -/
theorem exists_spanning_isTreeDecompositionOfWidthLe_of_hasPathwidthLe
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (hk : 1 ≤ k) (hpw : G.HasPathwidthLe (k - 1)) :
    ∃ (T : SimpleGraph V) (W : V → Set V),
      T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T W (mainWidthBound k) ∧
        ∀ v : V, v ∈ W v := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨m, W₀, hm, hnice, hcard₀⟩ := exists_isNicePathDecomposition_of_hasPathwidthLe hpw
  have hcard : ∀ i : Fin m, (W₀ i).ncard ≤ k := fun i ↦
    (hcard₀ i).trans (by omega)
  obtain ⟨φ, hφ⟩ :=
    exists_injOn_bag_coloring_of_isPathDecomposition hnice.isPathDecomposition hcard
  let hcomp := isCompatibleSeq_pathSubInterfaceGraph G W₀ hnice φ hφ
  let 𝔾_seq := pathSubInterfaceGraph G W₀ φ hφ
  let 𝔾_all := foldGlue 𝔾_seq (by omega) hcomp
  have ⟨hverts, hgraph, hleft, hright⟩ :=
    foldGlue_pathSubInterfaceGraph G hm W₀ hnice φ hφ
  let A : Fin m → Abstraction k := fun i ↦ (𝔾_seq i).toInterfaceGraph.abstraction
  let w : FreeSemigroup (Abstraction k) := freeSemigroupOfFn A (by omega)
  have hrep_seq (i : Fin m) :
      (𝔾_seq i).toInterfaceGraph.Represents (evalInterfaceWord (FreeSemigroup.of (A i))) := by
    rw [evalInterfaceWord_of, InterfaceGraph.represents_iff]
    change (𝔾_seq i).toInterfaceGraph.isoClass = ((𝔾_seq i).toInterfaceGraph.abstraction).val
    rw [InterfaceGraph.abstraction_val]
    exact ((𝔾_seq i).toInterfaceGraph.abstractionClass_eq_isoClass_of_isBasic
      (isBasic_pathSubInterfaceGraph G hm W₀ φ hφ i)).symm
  have hrep_all : 𝔾_all.toInterfaceGraph.Represents (evalInterfaceWord w) := by
    rw [evalInterfaceWord_freeSemigroupOfFn]
    refine foldGlue_represents 𝔾_seq (by omega) hcomp ?_
    intro i; simpa [evalInterfaceWord_of] using hrep_seq i
  have htech := complexity_induce_compl_le_of_represents hk w 𝔾_all.toInterfaceGraph hrep_all
    (Set.empty_subset _)
  have hsimon : w.factorizationHeight ≤ 3 * Fintype.card (Abstraction k) :=
    FreeSemigroup.factorizationHeight_le_three_mul_card w
  let eG : G ≃g 𝔾_all.toInterfaceGraph.graph.induce (∅ : Set 𝔾_all.verts)ᶜ :=
    { toEquiv :=
        { toFun := fun v ↦ ⟨⟨v, hverts ▸ Set.mem_univ v⟩, Set.notMem_empty _⟩
          invFun := fun z ↦ z.1.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      map_rel_iff' := by
        intro u v; simp only [Equiv.coe_fn_mk, induce_adj, SubInterfaceGraph.toInterfaceGraph_graph]
        rw [hgraph] }
  have hcmp : complexity G ≤ mainWidthBound k := by
    rw [Iso.complexity_eq eG]
    refine htech.trans (Nat.sub_le_sub_right ?_ 1)
    calc 3 * k * w.factorizationHeight
        ≤ 3 * k * (3 * Fintype.card (Abstraction k)) := Nat.mul_le_mul_left (3 * k) hsimon
      _ = 9 * k * Fintype.card (Abstraction k) := by
        rw [← Nat.mul_assoc, Nat.mul_right_comm 3 k 3]
  obtain ⟨T, W, hsuit⟩ := complexity_le_iff.mp hcmp
  exact ⟨T, W, hsuit.isTreeDecompositionOfWidthLe hconn⟩

/-- Main theorem: there exists a function `f : ℕ → ℕ` such that for
every `k : ℕ`, every finite connected graph `G` of pathwidth strictly less than `k` (`1 ≤ k` and
`G.HasPathwidthLe (k - 1)`, equivalently `G.pathwidth < k`) admits a tree decomposition `(T, W)`
of width at most `f k` indexed by a spanning tree `T ≤ G` such that every vertex belongs to its own
bag (`∀ v, v ∈ W v`). -/
theorem exists_bound_forall_connected_pathwidth_lt :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      G.Connected → G.pathwidth < k →
        ∃ (T : SimpleGraph V) (W : V → Set V),
          T ≤ G ∧ T.IsTree ∧ G.IsTreeDecompositionOfWidthLe T W (f k) ∧ ∀ v : V, v ∈ W v := by
  refine ⟨mainWidthBound, fun k V _ G hconn hpw ↦ ?_⟩
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hpw)
  have hpw_le : G.HasPathwidthLe (k - 1) :=
    (G.pathwidth_le_iff).mp (Nat.le_pred_of_lt hpw)
  exact exists_spanning_isTreeDecompositionOfWidthLe_of_hasPathwidthLe hconn hk hpw_le

/-- Concrete non-degenerate intended-domain verification on `pathGraph 4` (`k = 2`):
`pathGraph 4` is finite, connected, has `pathwidth = 1 < 2` (`HasPathwidthLe 1` and
`¬ HasPathwidthLe 0`), and receives a spanning tree decomposition `(T, W)` of width at most
`mainWidthBound 2` with `T ≤ pathGraph 4`, `T.IsTree`, and `∀ v, v ∈ W v`. -/
theorem exists_intended_domain_witness_pathGraph_four :
    (pathGraph 4).Connected ∧ (pathGraph 4).pathwidth < 2 ∧
      ¬ (pathGraph 4).HasPathwidthLe 0 ∧
      ∃ (T : SimpleGraph (Fin 4)) (W : Fin 4 → Set (Fin 4)),
        T ≤ pathGraph 4 ∧ T.IsTree ∧
          (pathGraph 4).IsTreeDecompositionOfWidthLe T W (mainWidthBound 2) ∧
          ∀ v : Fin 4, v ∈ W v := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hpw : (pathGraph 4).pathwidth = 1 := pathwidth_pathGraph_of_two_le (by decide)
  have hnot0 : ¬ (pathGraph 4).HasPathwidthLe 0 := by
    rw [← SimpleGraph.pathwidth_le_iff, hpw]; decide
  have hpw1 : (pathGraph 4).HasPathwidthLe (2 - 1) :=
    (SimpleGraph.pathwidth_le_iff).mp (by rw [hpw])
  obtain ⟨T, W, hle, hT, htd, hself⟩ :=
    exists_spanning_isTreeDecompositionOfWidthLe_of_hasPathwidthLe hconn (by decide) hpw1
  exact ⟨hconn, by omega, hnot0, T, W, hle, hT, htd, hself⟩

end Papers.arxiv_2602_24270
