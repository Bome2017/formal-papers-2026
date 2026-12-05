module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03856.CodegreeDecomposition
public import PaperLib.Combinatorics.ExtremalGraphTheory.OctagonFourCycle
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing Lemma for Fat Triangles (`lem:packing`) and Equation (3) (`eq:fat-triangles`)

This module formalizes Subsection 2.1 ("Fat triangles") of Zian Chen and Jinghua Deng, "The exact
generalized Turán number for $C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`), proving the
packing estimate for pair-common neighborhoods of triangles in $\tilde{G}_{\rho n}$ (Lemma 2.4)
and the $n^3 + O_\rho(n^2)$ upper bound on six-cycles charged to $3$-fat triples (Equation (3)).

## Main declarations

* `Papers.arxiv_2607_03856.activeFatVerts`: the set $V^*(\tilde{G}_L)$ of vertices of positive
  degree in $\tilde{G}_L$.
* `Papers.arxiv_2607_03856.trianglePairNeighborhood`,
  `Papers.arxiv_2607_03856.interiorTrianglePairNeighborhood`: the pair-common neighborhood
  union $P_T = \bigcup_{\{x, y\} \subset T} N_G(x, y)$ and its interior part
  $P_T^\circ = P_T \setminus V^*(\tilde{G}_L)$.
* `Papers.arxiv_2607_03856.card_inter_le_one_of_mem_cliqueFinset_three`,
  `Papers.arxiv_2607_03856.three_mul_card_cliqueFinset_three_le_card_edgeFinset`,
  `Papers.arxiv_2607_03856.three_mul_card_cliqueFinset_three_fatGraph_le`: edge-disjointness of
  triangles in $C_4$-free graphs and $3|\triangle(\tilde{G}_L)| \le |E(\tilde{G}_L)|$.
* `Papers.arxiv_2607_03856.card_inter_interiorTrianglePairNeighborhood_le`: the uniform bound
  $|P_T^\circ \cap P_{T'}^\circ| \le 27$ for distinct triangles $T, T' \in \triangle(\tilde{G}_L)$
  when $9 \le L$ and $G$ is $C_8$-free.
* `Papers.arxiv_2607_03856.sum_card_le_card_biUnion_add_sum_offDiag`: inclusion-exclusion
  overlap bound $\sum_{T \in \mathcal{F}} |A(T)| \le |\bigcup_{T \in \mathcal{F}} A(T)| +
  \sum_{T \ne T'} |A(T) \cap A(T')|$.
* `Papers.arxiv_2607_03856.exists_sum_card_trianglePairNeighborhood_le`: Lemma 2.4.
* `Papers.arxiv_2607_03856.exists_sum_three_fat_chargedCount_le`: Equation (3).

## Source correspondence

Corresponds to Subsection 2.1 (`\subsection{Fat triangles}`, lines 247–307) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`):
Lemma 2.4 and Equation (3).
Verified under the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset

/-! ### 1. Active Fat Vertices and Triangle Pair-Neighborhoods -/

section Definitions

/-- The set $V^*(\tilde{G}_L) = \{v \in V : d_{\tilde{G}_L}(v) \ge 1\}$ of vertices incident to at
least one edge of the threshold graph $\tilde{G}_L$. -/
@[expose] noncomputable def activeFatVerts {V : Type*} (G : SimpleGraph V) [Fintype V]
    (L : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ 1 ≤ (fatGraph G L).degree v

/-- Definitional unfolding of `activeFatVerts`. -/
theorem activeFatVerts_def {V : Type*} (G : SimpleGraph V) [Fintype V] (L : ℝ) :
    activeFatVerts G L =
      by classical exact Finset.univ.filter fun v : V ↦ 1 ≤ (fatGraph G L).degree v := rfl

/-- Membership characterization for `activeFatVerts G L`. -/
@[simp]
theorem mem_activeFatVerts {V : Type*} [Fintype V] {G : SimpleGraph V} {L : ℝ} {v : V} :
    v ∈ activeFatVerts G L ↔ ∃ w : V, (fatGraph G L).Adj v w := by
  classical
  dsimp only [activeFatVerts]
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ← (fatGraph G L).card_neighborFinset_eq_degree,
    Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.Nonempty, mem_neighborFinset]

/-- Total number of vertices in $V^*(\tilde{G}_L)$ is at most $2 |E(\tilde{G}_L)|$. -/
theorem card_activeFatVerts_le_two_mul_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) :
    #(activeFatVerts G L) ≤ 2 * #((fatGraph G L).edgeFinset) := by
  have hle : #(activeFatVerts G L) ≤ ∑ v ∈ activeFatVerts G L, (fatGraph G L).degree v := by
    calc #(activeFatVerts G L) = ∑ _ ∈ activeFatVerts G L, 1 := by simp
      _ ≤ ∑ v ∈ activeFatVerts G L, (fatGraph G L).degree v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        obtain ⟨w, hw⟩ := mem_activeFatVerts.mp hv
        rw [← (fatGraph G L).card_neighborFinset_eq_degree, Nat.one_le_iff_ne_zero,
          Finset.card_ne_zero]
        exact ⟨w, ((fatGraph G L).mem_neighborFinset v w).mpr hw⟩
  have hsum : ∑ v ∈ activeFatVerts G L, (fatGraph G L).degree v ≤
      ∑ v : V, (fatGraph G L).degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdeg := (fatGraph G L).sum_degrees_eq_twice_card_edges
  omega

/-- Pair-common neighborhood union $P_T = \bigcup_{\{x, y\} \subset T} (N_G(x) \cap N_G(y))$
associated with a vertex subset $T$. -/
@[expose] def trianglePairNeighborhood {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  T.offDiag.biUnion fun p ↦ G.neighborFinset p.1 ∩ G.neighborFinset p.2

/-- Definitional unfolding of `trianglePairNeighborhood`. -/
theorem trianglePairNeighborhood_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V) :
    trianglePairNeighborhood G T =
      T.offDiag.biUnion fun p ↦ G.neighborFinset p.1 ∩ G.neighborFinset p.2 := rfl

/-- Membership characterization for `trianglePairNeighborhood G T`. -/
@[simp]
theorem mem_trianglePairNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {z : V} :
    z ∈ trianglePairNeighborhood G T ↔
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ G.Adj x z ∧ G.Adj y z := by
  simp only [trianglePairNeighborhood_def, Finset.mem_biUnion, Finset.mem_offDiag,
    Finset.mem_inter, G.mem_neighborFinset, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy, hxy⟩, hxz, hyz⟩ ↦ ⟨x, hx, y, hy, hxy, hxz, hyz⟩,
    fun ⟨x, hx, y, hy, hxy, hxz, hyz⟩ ↦ ⟨x, y, ⟨hx, hy, hxy⟩, hxz, hyz⟩⟩

/-- Explicit union formula for `trianglePairNeighborhood` on a triple $\{a, b, c\}$. -/
theorem trianglePairNeighborhood_triple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    trianglePairNeighborhood G {a, b, c} =
      (G.neighborFinset a ∩ G.neighborFinset b) ∪
      (G.neighborFinset b ∩ G.neighborFinset c) ∪
      (G.neighborFinset c ∩ G.neighborFinset a) := by
  ext z
  simp only [mem_trianglePairNeighborhood, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset]
  constructor
  · rintro ⟨x, rfl | rfl | rfl, y, rfl | rfl | rfl, hxy, hxz, hyz⟩ <;>
      first
      | exact absurd rfl hxy
      | exact Or.inl (Or.inl ⟨hxz, hyz⟩)
      | exact Or.inl (Or.inl ⟨hyz, hxz⟩)
      | exact Or.inl (Or.inr ⟨hxz, hyz⟩)
      | exact Or.inl (Or.inr ⟨hyz, hxz⟩)
      | exact Or.inr ⟨hxz, hyz⟩
      | exact Or.inr ⟨hyz, hxz⟩
  · rintro ((⟨ha, hb⟩ | ⟨hb, hc⟩) | ⟨hc, ha⟩)
    · exact ⟨a, Or.inl rfl, b, Or.inr (Or.inl rfl), hab, ha, hb⟩
    · exact ⟨b, Or.inr (Or.inl rfl), c, Or.inr (Or.inr rfl), hbc, hb, hc⟩
    · exact ⟨c, Or.inr (Or.inr rfl), a, Or.inl rfl, hca, hc, ha⟩

/-- Average pair codegree $\mu(T)$ is bounded above by $|P_T|$ for every 3-element set $T$. -/
theorem tripleAvgCodegree_le_card_trianglePairNeighborhood {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} (hT : #T = 3) :
    tripleAvgCodegree G T ≤ #(trianglePairNeighborhood G T) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  rw [tripleAvgCodegree_eq_of_triple G hab hbc hac.symm,
    trianglePairNeighborhood_triple G hab hbc hac.symm]
  set U := (G.neighborFinset a ∩ G.neighborFinset b) ∪
    (G.neighborFinset b ∩ G.neighborFinset c) ∪ (G.neighborFinset c ∩ G.neighborFinset a)
  have h1 : (pairCodegree G a b : ℝ) ≤ (#U : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
  have h2 : (pairCodegree G b c : ℝ) ≤ (#U : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)
  have h3 : (pairCodegree G c a : ℝ) ≤ (#U : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_right
  linarith

/-- Interior pair-common neighborhood $P_T^\circ = P_T \setminus V^*(\tilde{G}_L)$. -/
@[expose] noncomputable def interiorTrianglePairNeighborhood {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (L : ℝ) (T : Finset V) : Finset V :=
  trianglePairNeighborhood G T \ activeFatVerts G L

/-- Definitional unfolding of `interiorTrianglePairNeighborhood`. -/
theorem interiorTrianglePairNeighborhood_def {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (L : ℝ) (T : Finset V) :
    interiorTrianglePairNeighborhood G L T =
      trianglePairNeighborhood G T \ activeFatVerts G L := rfl

/-- Membership characterization for `interiorTrianglePairNeighborhood G L T`. -/
@[simp]
theorem mem_interiorTrianglePairNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℝ} {T : Finset V} {z : V} :
    z ∈ interiorTrianglePairNeighborhood G L T ↔
      z ∈ trianglePairNeighborhood G T ∧ z ∉ activeFatVerts G L :=
  Finset.mem_sdiff

/-- Cardinality comparison $|P_T| \le |P_T^\circ| + |V^*(\tilde{G}_L)|$. -/
theorem card_trianglePairNeighborhood_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (T : Finset V) :
    #(trianglePairNeighborhood G T) ≤
      #(interiorTrianglePairNeighborhood G L T) + #(activeFatVerts G L) := by
  rw [interiorTrianglePairNeighborhood_def]
  have hsub : trianglePairNeighborhood G T ⊆
      (trianglePairNeighborhood G T \ activeFatVerts G L) ∪ activeFatVerts G L := by
    intro x hx; by_cases h : x ∈ activeFatVerts G L <;> simp [hx, h]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end Definitions

/-! ### 2. Triangles in `C_4`-Free Graphs and `3`-Fat Triples -/

section TrianglesInC4Free

/-- Decidable instance for `IsIFat G L S i`. -/
noncomputable instance instDecidableIsIFat {V : Type*} (G : SimpleGraph V) (L : ℝ)
    (S : Finset V) (i : ℕ) : Decidable (IsIFat G L S i) :=
  Classical.dec _

/-- Any two distinct triangles in a $C_4$-free simple graph share at most one vertex. -/
theorem card_inter_le_one_of_mem_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hfree : (cycleGraph 4).Free H)
    {T₁ T₂ : Finset V} (hT₁ : T₁ ∈ H.cliqueFinset 3) (hT₂ : T₂ ∈ H.cliqueFinset 3)
    (hne : T₁ ≠ T₂) : #(T₁ ∩ T₂) ≤ 1 := by
  by_contra! hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_inter] at hu hv
  rw [mem_cliqueFinset_iff, isNClique_iff] at hT₁ hT₂
  obtain ⟨w₁, hw₁T₁, hw₁T₂⟩ := Finset.not_subset.mp
    (fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by omega)))
  obtain ⟨w₂, hw₂T₂, hw₂T₁⟩ := Finset.not_subset.mp
    (fun hsub ↦ hne.symm (Finset.eq_of_subset_of_card_le hsub (by omega)))
  have hw₁u : w₁ ≠ u := fun h ↦ hw₁T₂ (h ▸ hu.2)
  have hw₁v : w₁ ≠ v := fun h ↦ hw₁T₂ (h ▸ hv.2)
  have hw₂u : w₂ ≠ u := fun h ↦ hw₂T₁ (h ▸ hu.1)
  have hw₂v : w₂ ≠ v := fun h ↦ hw₂T₁ (h ▸ hv.1)
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hw₁T₂ (h ▸ hw₂T₂)
  let l : List V := [u, w₁, v, w₂]
  have hnd : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hw₁u.symm, huv, hw₂u.symm⟩, ⟨hw₁v, hw₁₂⟩, hw₂v.symm⟩
  let x : Fin 4 → V := fun i ↦ l[i.val]'(by simp [l])
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hx_adj : ∀ i : Fin 4, H.Adj (x i) (x (i + 1)) := fun i ↦ by
    fin_cases i
    · exact hT₁.1 hu.1 hw₁T₁ hw₁u.symm
    · exact hT₁.1 hw₁T₁ hv.1 hw₁v
    · exact hT₂.1 hv.2 hw₂T₂ hw₂v.symm
    · exact hT₂.1 hw₂T₂ hu.2 hw₂u
  exact hfree ⟨⟨x, fun {i j} hij ↦ by
    rcases cycleGraph_adj.mp hij with h | h
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 j]; exact (hx_adj j).symm
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 i]; exact hx_adj i⟩, hx_inj⟩

/-- In a finite $C_4$-free simple graph $H$, $3 |\triangle(H)| \le |E(H)|$. -/
theorem three_mul_card_cliqueFinset_three_le_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hfree : (cycleGraph 4).Free H) :
    3 * #(H.cliqueFinset 3) ≤ #H.edgeFinset := by
  have hbelow : ∀ T ∈ H.cliqueFinset 3, 3 ≤ #(H.edgeFinset.filter fun e ↦ e ∈ T.sym2) := by
    intro T hT
    rw [mem_cliqueFinset_iff, isNClique_iff] at hT
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hT.2
    have hsub : ({s(u, v), s(v, w), s(w, u)} : Finset (Sym2 V)) ⊆
        H.edgeFinset.filter fun e ↦ e ∈ ({u, v, w} : Finset V).sym2 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_sym2_iff,
        Finset.mem_insert, Finset.mem_singleton]
      rcases he with rfl | rfl | rfl
      · exact ⟨hT.1 (by simp) (by simp) huv,
          fun z hz ↦ by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp⟩
      · exact ⟨hT.1 (by simp) (by simp) hvw,
          fun z hz ↦ by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp⟩
      · exact ⟨hT.1 (by simp) (by simp) huw.symm,
          fun z hz ↦ by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp⟩
    have hcard3 : #({s(u, v), s(v, w), s(w, u)} : Finset (Sym2 V)) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Sym2.eq_iff]; aesop
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; aesop
    exact hcard3 ▸ Finset.card_le_card hsub
  have habove : ∀ e ∈ H.edgeFinset, #((H.cliqueFinset 3).filter fun T ↦ e ∈ T.sym2) ≤ 1 := by
    intro e he
    rw [Finset.card_le_one]
    intro T₁ hT₁ T₂ hT₂
    rw [Finset.mem_filter] at hT₁ hT₂
    by_contra hne
    have hinter := card_inter_le_one_of_mem_cliqueFinset_three hfree hT₁.1 hT₂.1 hne
    refine Sym2.ind (fun x y hxy_mem hT₁_sym hT₂_sym ↦ ?_) e he hT₁.2 hT₂.2
    have hxy : x ≠ y := H.ne_of_adj (mem_edgeFinset.mp hxy_mem)
    rw [Finset.mem_sym2_iff] at hT₁_sym hT₂_sym
    have hsub : ({x, y} : Finset V) ⊆ T₁ ∩ T₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter]
      rcases hz with hzx | hzy
      · subst hzx; exact ⟨hT₁_sym z (by simp), hT₂_sym z (by simp)⟩
      · subst hzy; exact ⟨hT₁_sym z (by simp), hT₂_sym z (by simp)⟩
    have hcard2 : #({x, y} : Finset V) = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub
    omega
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (T : Finset V) (e : Sym2 V) ↦ e ∈ T.sym2)
    (s := H.cliqueFinset 3) (t := H.edgeFinset)
  simp only [Finset.bipartiteBelow, Finset.bipartiteAbove] at hcount
  have h1 : 3 * #(H.cliqueFinset 3) ≤
      ∑ T ∈ H.cliqueFinset 3, #(H.edgeFinset.filter fun e ↦ e ∈ T.sym2) := by
    calc 3 * #(H.cliqueFinset 3) = ∑ _ ∈ H.cliqueFinset 3, 3 := by simp [mul_comm]
      _ ≤ ∑ T ∈ H.cliqueFinset 3, #(H.edgeFinset.filter fun e ↦ e ∈ T.sym2) :=
        Finset.sum_le_sum hbelow
  have h2 : ∑ e ∈ H.edgeFinset, #((H.cliqueFinset 3).filter fun T ↦ e ∈ T.sym2) ≤
      #H.edgeFinset := by
    calc ∑ e ∈ H.edgeFinset, #((H.cliqueFinset 3).filter fun T ↦ e ∈ T.sym2)
        ≤ ∑ _ ∈ H.edgeFinset, 1 := Finset.sum_le_sum habove
      _ = #H.edgeFinset := by simp
  omega

/-- For a finite $C_8$-free graph $G$ and $8 \le L$, $3|\triangle(\tilde{G}_L)| \le
|E(\tilde{G}_L)|$. -/
theorem three_mul_card_cliqueFinset_three_fatGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {L : ℝ} (hL : 8 ≤ L) :
    3 * #((fatGraph G L).cliqueFinset 3) ≤ #((fatGraph G L).edgeFinset) :=
  three_mul_card_cliqueFinset_three_le_card_edgeFinset (fatGraph G L)
    (free_cycleGraph_four_fatGraph_of_eight_le hfree hL)

/-- The $3$-fat triples of $G$ at threshold $L$ coincide with the triangles of $\tilde{G}_L$. -/
theorem filter_isIFat_three_eq_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) :
    (Finset.univ.powersetCard 3).filter (fun T ↦ IsIFat G L T 3) =
      (fatGraph G L).cliqueFinset 3 := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    mem_cliqueFinset_iff, isNClique_iff]
  constructor
  · rintro ⟨hcard, hfat⟩
    refine ⟨?_, hcard⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [isIFat_three_triple_iff G L huv hvw huw.symm] at hfat
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hfat.1
    · exact hfat.2.2.symm
    · exact hfat.1.symm
    · exact absurd rfl hxy
    · exact hfat.2.1
    · exact hfat.2.2
    · exact hfat.2.1.symm
    · exact absurd rfl hxy
  · rintro ⟨hclique, hcard⟩
    refine ⟨hcard, ?_⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [isIFat_three_triple_iff G L huv hvw huw.symm]
    have hu : u ∈ ({u, v, w} : Finset V) := Finset.mem_insert_self u _
    have hv : v ∈ ({u, v, w} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
    have hw : w ∈ ({u, v, w} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    exact ⟨hclique hu hv huv, hclique hv hw hvw, hclique hw hu huw.symm⟩

end TrianglesInC4Free

/-! ### 3. Pairwise Intersection Bound for Interior Pair-Neighborhoods -/

section PairwiseIntersection

private lemma not_free_cycleGraph_eight_of_nodup {V : Type*} {G : SimpleGraph V}
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : V}
    (hnd : [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇].Nodup)
    (h01 : G.Adj a₀ a₁) (h12 : G.Adj a₁ a₂) (h23 : G.Adj a₂ a₃) (h34 : G.Adj a₃ a₄)
    (h45 : G.Adj a₄ a₅) (h56 : G.Adj a₅ a₆) (h67 : G.Adj a₆ a₇) (h70 : G.Adj a₇ a₀) :
    ¬ (cycleGraph 8).Free G := by
  let l : List V := [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
  let x : Fin 8 → V := fun i ↦ l[i.val]'(by simp [l])
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hx_adj : ∀ i : Fin 8, G.Adj (x i) (x (i + 1)) := fun i ↦ by
    fin_cases i <;> assumption
  exact fun hfree ↦ hfree ⟨⟨x, fun {i j} hij ↦ by
    rcases cycleGraph_adj.mp hij with h | h
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 j]; exact (hx_adj j).symm
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 i]; exact hx_adj i⟩, hx_inj⟩

private lemma exists_other_in_triple {V : Type*} {T : Finset V}
    (hT : #T = 3) {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ T :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hcard2 : #({a, b} : Finset V) = 2 := Finset.card_pair hab
  have hsdiff : #(T \ {a, b}) = 1 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsdiff
  have hc_mem : c ∈ T \ {a, b} := hc ▸ Finset.mem_singleton_self c
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
  exact ⟨c, hc_mem.1, hc_mem.2.1, hc_mem.2.2⟩

private lemma neighborFinset_inter_eq_of_pair_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x₁ y₁ a b : V} (hxy : x₁ ≠ y₁)
    (hp : ({x₁, y₁} : Finset V) = {a, b}) :
    G.neighborFinset x₁ ∩ G.neighborFinset y₁ = G.neighborFinset a ∩ G.neighborFinset b := by
  have hx₁ : x₁ = a ∨ x₁ = b := by
    have hmem : x₁ ∈ ({a, b} : Finset V) := hp ▸ Finset.mem_insert_self x₁ {y₁}
    simpa using hmem
  have hy₁ : y₁ = a ∨ y₁ = b := by
    have hmem : y₁ ∈ ({a, b} : Finset V) :=
      hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    simpa using hmem
  rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Finset.inter_comm _ _
  · exact absurd rfl hxy

private lemma exists_commonNeighbor_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} (hL : 9 ≤ L)
    {u v : V} (hadj : (fatGraph G L).Adj u v) (F : Finset V) (hF : #F ≤ 8) :
    ∃ w ∈ G.neighborFinset u ∩ G.neighborFinset v, w ∉ F := by
  have hcd : 9 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) := by
    have h9 : (9 : ℝ) ≤ (pairCodegree G u v : ℝ) :=
      hL.trans (fatGraph_adj_iff_pairCodegree.mp hadj).2
    exact_mod_cast h9
  have hpos : 0 < #((G.neighborFinset u ∩ G.neighborFinset v) \ F) := by
    have hsdiff := Finset.le_card_sdiff F (G.neighborFinset u ∩ G.neighborFinset v)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩

private lemma card_inter_pair_interior_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {L : ℝ} (hL : 9 ≤ L)
    {T T' : Finset V} (hT : T ∈ (fatGraph G L).cliqueFinset 3)
    (hT' : T' ∈ (fatGraph G L).cliqueFinset 3) (hTT' : T ≠ T')
    {x₁ y₁ x₂ y₂ : V} (hx₁ : x₁ ∈ T) (hy₁ : y₁ ∈ T) (hxy₁ : x₁ ≠ y₁)
    (hx₂ : x₂ ∈ T') (hy₂ : y₂ ∈ T') (hxy₂ : x₂ ≠ y₂) :
    #(((G.neighborFinset x₁ ∩ G.neighborFinset y₁) \ activeFatVerts G L) ∩
      ((G.neighborFinset x₂ ∩ G.neighborFinset y₂) \ activeFatVerts G L)) ≤ 3 := by
  by_cases hdisj : Disjoint ({x₁, y₁} : Finset V) {x₂, y₂}
  · rw [Finset.disjoint_left] at hdisj
    have hx₁_mem : x₁ ∈ ({x₁, y₁} : Finset V) := Finset.mem_insert_self x₁ {y₁}
    have hy₁_mem : y₁ ∈ ({x₁, y₁} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    have hx₂_mem : x₂ ∈ ({x₂, y₂} : Finset V) := Finset.mem_insert_self x₂ {y₂}
    have hy₂_mem : y₂ ∈ ({x₂, y₂} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
    have hsub :
        ((G.neighborFinset x₁ ∩ G.neighborFinset y₁) \ activeFatVerts G L) ∩
        ((G.neighborFinset x₂ ∩ G.neighborFinset y₂) \ activeFatVerts G L) ⊆
          G.neighborFinset x₁ ∩ G.neighborFinset y₁ ∩
          G.neighborFinset x₂ ∩ G.neighborFinset y₂ := by
      intro w hw
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hw ⊢
      exact ⟨⟨⟨hw.1.1.1, hw.1.1.2⟩, hw.2.1.1⟩, hw.2.1.2⟩
    exact (Finset.card_le_card hsub).trans
      (card_commonNeighbors_four_le_three hfree hxy₁
        (fun h ↦ hdisj hx₁_mem (h ▸ hx₂_mem)) (fun h ↦ hdisj hx₁_mem (h ▸ hy₂_mem))
        (fun h ↦ hdisj hy₁_mem (h ▸ hx₂_mem)) (fun h ↦ hdisj hy₁_mem (h ▸ hy₂_mem)) hxy₂)
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨a, ha₁, ha₂⟩ := hdisj
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
    have hb_ex : ∃ b : V, a ≠ b ∧ ({x₁, y₁} : Finset V) = {a, b} := by
      rcases ha₁ with hax | hay
      · exact ⟨y₁, hax ▸ hxy₁, by simp [hax]⟩
      · exact ⟨x₁, hay ▸ hxy₁.symm, by simp [hay, Finset.pair_comm]⟩
    have hd_ex : ∃ d : V, a ≠ d ∧ ({x₂, y₂} : Finset V) = {a, d} := by
      rcases ha₂ with hax | hay
      · exact ⟨y₂, hax ▸ hxy₂, by simp [hax]⟩
      · exact ⟨x₂, hay ▸ hxy₂.symm, by simp [hay, Finset.pair_comm]⟩
    obtain ⟨b, hab, hpair₁⟩ := hb_ex
    obtain ⟨d, had, hpair₂⟩ := hd_ex
    have hab_sub : ({a, b} : Finset V) ⊆ T :=
      hpair₁ ▸ Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hy₁)
    have had_sub : ({a, d} : Finset V) ⊆ T' :=
      hpair₂ ▸ Finset.insert_subset hx₂ (Finset.singleton_subset_iff.mpr hy₂)
    have haT : a ∈ T := hab_sub (by simp)
    have hbT : b ∈ T := hab_sub (by simp)
    have haT' : a ∈ T' := had_sub (by simp)
    have hdT' : d ∈ T' := had_sub (by simp)
    have hT_info := hT
    have hT'_info := hT'
    rw [mem_cliqueFinset_iff, isNClique_iff] at hT_info hT'_info
    obtain ⟨c, hcT, hca, hcb⟩ := exists_other_in_triple hT_info.2 haT hbT hab
    obtain ⟨h, hhT', hha, hhd⟩ := exists_other_in_triple hT'_info.2 haT' hdT' had
    have hc4 : (cycleGraph 4).Free (fatGraph G L) :=
      free_cycleGraph_four_fatGraph_of_eight_le hfree (by linarith)
    have hinter1 := card_inter_le_one_of_mem_cliqueFinset_three hc4 hT hT' hTT'
    have hnot_mem_T' : ∀ z ∈ T, z ≠ a → z ∉ T' := by
      intro z hz hza hzT'
      have hsub : ({a, z} : Finset V) ⊆ T ∩ T' :=
        Finset.insert_subset (Finset.mem_inter.mpr ⟨haT, haT'⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hz, hzT'⟩))
      have hcard2 : #({a, z} : Finset V) = 2 := Finset.card_pair hza.symm
      have := Finset.card_le_card hsub
      omega
    have hbd : b ≠ d := fun h' ↦ hnot_mem_T' b hbT hab.symm (h' ▸ hdT')
    have hbh : b ≠ h := fun h' ↦ hnot_mem_T' b hbT hab.symm (h' ▸ hhT')
    have hcd : c ≠ d := fun h' ↦ hnot_mem_T' c hcT hca (h' ▸ hdT')
    have hch : c ≠ h := fun h' ↦ hnot_mem_T' c hcT hca (h' ▸ hhT')
    rw [neighborFinset_inter_eq_of_pair_eq G hxy₁ hpair₁,
      neighborFinset_inter_eq_of_pair_eq G hxy₂ hpair₂]
    suffices hle1 :
        #(((G.neighborFinset a ∩ G.neighborFinset b) \ activeFatVerts G L) ∩
          ((G.neighborFinset a ∩ G.neighborFinset d) \ activeFatVerts G L)) ≤ 1 by omega
    by_contra! hgt1
    obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := Finset.one_lt_card.mp hgt1
    simp only [Finset.mem_inter, Finset.mem_sdiff, G.mem_neighborFinset,
      mem_activeFatVerts, not_exists] at hw₁ hw₂
    have hadj_ab : (fatGraph G L).Adj a b := hT_info.1 haT hbT hab
    have hadj_ac : (fatGraph G L).Adj a c := hT_info.1 haT hcT hca.symm
    have hadj_ad : (fatGraph G L).Adj a d := hT'_info.1 haT' hdT' had
    have hadj_dh : (fatGraph G L).Adj d h := hT'_info.1 hdT' hhT' hhd.symm
    have hadj_ha : (fatGraph G L).Adj h a := hT'_info.1 hhT' haT' hha
    have havoid : ∀ w : V, (∀ u : V, ¬ (fatGraph G L).Adj w u) →
        ∀ v ∈ ({a, b, c, d, h} : Finset V), w ≠ v := by
      intro w hnot v hv heq; subst heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hnot b hadj_ab
      · exact hnot a hadj_ab.symm
      · exact hnot a hadj_ac.symm
      · exact hnot a hadj_ad.symm
      · exact hnot a hadj_ha
    let F₁ : Finset V := {a, b, c, d, h, w₁, w₂}
    have hF₁_le : #F₁ ≤ 7 := by
      dsimp only [F₁]
      have c1 := Finset.card_insert_le a {b, c, d, h, w₁, w₂}
      have c2 := Finset.card_insert_le b {c, d, h, w₁, w₂}
      have c3 := Finset.card_insert_le c {d, h, w₁, w₂}
      have c4 := Finset.card_insert_le d {h, w₁, w₂}
      have c5 := Finset.card_insert_le h {w₁, w₂}
      have c6 := Finset.card_insert_le w₁ ({w₂} : Finset V)
      have c7 := Finset.card_singleton w₂
      omega
    obtain ⟨y, hy_mem, hy_not⟩ := exists_commonNeighbor_notMem G hL hadj_dh F₁ (by omega)
    let F₂ : Finset V := insert y F₁
    have hF₂_le : #F₂ ≤ 8 := (Finset.card_insert_le y F₁).trans (by omega)
    obtain ⟨z, hz_mem, hz_not⟩ := exists_commonNeighbor_notMem G hL hadj_ha F₂ hF₂_le
    simp only [Finset.mem_inter, G.mem_neighborFinset] at hy_mem hz_mem
    simp only [F₂, F₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not hz_not
    rcases hy_not with ⟨hya, hyb, _, hyd, hyh, hyw₁, hyw₂⟩
    rcases hz_not with ⟨hzy, hza, hzb, _, hzd, hzh, hzw₁, hzw₂⟩
    have hnd : [b, w₁, d, y, h, z, a, w₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨(havoid w₁ hw₁.1.2 b (by simp)).symm, hbd, Ne.symm hyb, hbh,
          Ne.symm hzb, hab.symm, (havoid w₂ hw₂.1.2 b (by simp)).symm⟩,
        ⟨havoid w₁ hw₁.1.2 d (by simp), Ne.symm hyw₁, havoid w₁ hw₁.1.2 h (by simp),
          Ne.symm hzw₁, havoid w₁ hw₁.1.2 a (by simp), hw₁₂⟩,
        ⟨Ne.symm hyd, hhd.symm, Ne.symm hzd, had.symm, (havoid w₂ hw₂.1.2 d (by simp)).symm⟩,
        ⟨hyh, Ne.symm hzy, hya, hyw₂⟩,
        ⟨Ne.symm hzh, hha, (havoid w₂ hw₂.1.2 h (by simp)).symm⟩,
        ⟨hza, hzw₂⟩,
        (havoid w₂ hw₂.1.2 a (by simp)).symm⟩
    exact not_free_cycleGraph_eight_of_nodup hnd
      hw₁.1.1.2 hw₁.2.1.2.symm hy_mem.1 hy_mem.2.symm
      hz_mem.1 hz_mem.2.symm hw₂.1.1.1 hw₂.1.1.2.symm hfree

private lemma interior_eq_biUnion_fin3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) {T : Finset V} {u₁ u₂ u₃ : V}
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃) (hTeq : T = {u₁, u₂, u₃}) :
    interiorTrianglePairNeighborhood G L T =
      Finset.univ.biUnion fun i : Fin 3 ↦ match i with
        | 0 => (G.neighborFinset u₁ ∩ G.neighborFinset u₂) \ activeFatVerts G L
        | 1 => (G.neighborFinset u₂ ∩ G.neighborFinset u₃) \ activeFatVerts G L
        | 2 => (G.neighborFinset u₃ ∩ G.neighborFinset u₁) \ activeFatVerts G L := by
  rw [interiorTrianglePairNeighborhood_def, hTeq,
    trianglePairNeighborhood_triple G hu₁₂ hu₂₃ hu₁₃.symm]
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨(h | h) | h, hnot⟩
    · exact ⟨0, Finset.mem_sdiff.mpr ⟨h, hnot⟩⟩
    · exact ⟨1, Finset.mem_sdiff.mpr ⟨h, hnot⟩⟩
    · exact ⟨2, Finset.mem_sdiff.mpr ⟨h, hnot⟩⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp only [Finset.mem_sdiff] at hi ⊢ <;> tauto

/-- Pairwise intersection bound: for $9 \le L$ and $G$ being $C_8$-free, any two distinct
triangles $T, T' \in \triangle(\tilde{G}_L)$ satisfy $|P_T^\circ \cap P_{T'}^\circ| \le 27$. -/
theorem card_inter_interiorTrianglePairNeighborhood_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {L : ℝ} (hL : 9 ≤ L)
    {T T' : Finset V} (hT : T ∈ (fatGraph G L).cliqueFinset 3)
    (hT' : T' ∈ (fatGraph G L).cliqueFinset 3) (hTT' : T ≠ T') :
    #(interiorTrianglePairNeighborhood G L T ∩
      interiorTrianglePairNeighborhood G L T') ≤ 27 := by
  have hT_card : #T = 3 := by rw [mem_cliqueFinset_iff, isNClique_iff] at hT; exact hT.2
  have hT'_card : #T' = 3 := by rw [mem_cliqueFinset_iff, isNClique_iff] at hT'; exact hT'.2
  obtain ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, hTeq⟩ := Finset.card_eq_three.mp hT_card
  obtain ⟨v₁, v₂, v₃, hv₁₂, hv₁₃, hv₂₃, hT'eq⟩ := Finset.card_eq_three.mp hT'_card
  have hu₁T : u₁ ∈ T := hTeq ▸ by simp
  have hu₂T : u₂ ∈ T := hTeq ▸ by simp
  have hu₃T : u₃ ∈ T := hTeq ▸ by simp
  have hv₁T' : v₁ ∈ T' := hT'eq ▸ by simp
  have hv₂T' : v₂ ∈ T' := hT'eq ▸ by simp
  have hv₃T' : v₃ ∈ T' := hT'eq ▸ by simp
  let A : Fin 3 → Finset V := fun i ↦ match i with
    | 0 => (G.neighborFinset u₁ ∩ G.neighborFinset u₂) \ activeFatVerts G L
    | 1 => (G.neighborFinset u₂ ∩ G.neighborFinset u₃) \ activeFatVerts G L
    | 2 => (G.neighborFinset u₃ ∩ G.neighborFinset u₁) \ activeFatVerts G L
  let B : Fin 3 → Finset V := fun j ↦ match j with
    | 0 => (G.neighborFinset v₁ ∩ G.neighborFinset v₂) \ activeFatVerts G L
    | 1 => (G.neighborFinset v₂ ∩ G.neighborFinset v₃) \ activeFatVerts G L
    | 2 => (G.neighborFinset v₃ ∩ G.neighborFinset v₁) \ activeFatVerts G L
  have hsub_union :
      interiorTrianglePairNeighborhood G L T ∩ interiorTrianglePairNeighborhood G L T' ⊆
        (Finset.univ ×ˢ Finset.univ : Finset (Fin 3 × Fin 3)).biUnion
          fun p ↦ A p.1 ∩ B p.2 := by
    rw [interior_eq_biUnion_fin3 G L hu₁₂ hu₁₃ hu₂₃ hTeq,
      interior_eq_biUnion_fin3 G L hv₁₂ hv₁₃ hv₂₃ hT'eq]
    intro z hz
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_product] at hz ⊢
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hz
    exact ⟨(i, j), hi, hj⟩
  have hpair_bd : ∀ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 3 × Fin 3)),
      #(A p.1 ∩ B p.2) ≤ 3 := by
    rintro ⟨i, j⟩ _
    fin_cases i <;> fin_cases j <;> dsimp only [A, B]
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT' hu₁T hu₂T hu₁₂ hv₁T' hv₂T' hv₁₂
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT' hu₁T hu₂T hu₁₂ hv₂T' hv₃T' hv₂₃
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT'
        hu₁T hu₂T hu₁₂ hv₃T' hv₁T' hv₁₃.symm
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT' hu₂T hu₃T hu₂₃ hv₁T' hv₂T' hv₁₂
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT' hu₂T hu₃T hu₂₃ hv₂T' hv₃T' hv₂₃
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT'
        hu₂T hu₃T hu₂₃ hv₃T' hv₁T' hv₁₃.symm
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT'
        hu₃T hu₁T hu₁₃.symm hv₁T' hv₂T' hv₁₂
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT'
        hu₃T hu₁T hu₁₃.symm hv₂T' hv₃T' hv₂₃
    · exact card_inter_pair_interior_le_three hfree hL hT hT' hTT'
        hu₃T hu₁T hu₁₃.symm hv₃T' hv₁T' hv₁₃.symm
  calc #(interiorTrianglePairNeighborhood G L T ∩ interiorTrianglePairNeighborhood G L T')
      ≤ #((Finset.univ ×ˢ Finset.univ : Finset (Fin 3 × Fin 3)).biUnion
          fun p ↦ A p.1 ∩ B p.2) := Finset.card_le_card hsub_union
    _ ≤ ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 3 × Fin 3)), #(A p.1 ∩ B p.2) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 3 × Fin 3)), 3 :=
        Finset.sum_le_sum hpair_bd
    _ = 27 := by decide

end PairwiseIntersection

/-! ### 4. Finset Family Overlap Inequality and Lemma 2.4 (`lem:packing`) -/

section PackingLemma

private lemma sum_card_eq_sum_card_filter {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (U : Finset β) (B : ι → Finset β) (hsub : ∀ a ∈ s, B a ⊆ U) :
    ∑ a ∈ s, #(B a) = ∑ x ∈ U, #(s.filter fun a ↦ x ∈ B a) := by
  classical
  have hrewrite : ∀ a ∈ s, #(B a) = ∑ x ∈ U, if x ∈ B a then 1 else 0 := fun a ha ↦ by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub a ha)]; simp
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_filter]

/-- Inclusion-exclusion overlap bound for a finite family of finite sets:
$\sum_{T \in \mathcal{F}} |A(T)| \le |\bigcup_{T \in \mathcal{F}} A(T)| +
\sum_{(T_1, T_2) \in \mathcal{F}^{\mathrm{offDiag}}} |A(T_1) \cap A(T_2)|$. -/
theorem sum_card_le_card_biUnion_add_sum_offDiag {α β : Type*} [DecidableEq β]
    (ℱ : Finset α) (A : α → Finset β) :
    ∑ T ∈ ℱ, #(A T) ≤ #(ℱ.biUnion A) + ∑ p ∈ ℱ.offDiag, #(A p.1 ∩ A p.2) := by
  classical
  let U : Finset β := ℱ.biUnion A
  have h1 := sum_card_eq_sum_card_filter ℱ U A fun T hT ↦ Finset.subset_biUnion_of_mem A hT
  have h2_raw := sum_card_eq_sum_card_filter ℱ.offDiag U (fun p ↦ A p.1 ∩ A p.2) fun p hp ↦
    Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem A (Finset.mem_offDiag.mp hp).1)
  have h2 : ∑ p ∈ ℱ.offDiag, #(A p.1 ∩ A p.2) =
      ∑ x ∈ U, #((ℱ.filter fun T ↦ x ∈ A T).offDiag) := by
    rw [h2_raw]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
    ext ⟨T₁, T₂⟩; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_inter]; tauto
  have hU : #U = ∑ _ ∈ U, 1 := by simp
  rw [h1, h2, hU, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.offDiag_card]
  set k := #(ℱ.filter fun T ↦ x ∈ A T)
  rcases k with _ | _ | k
  · decide
  · decide
  · have hmul : 2 * (k + 1 + 1) ≤ (k + 1 + 1) * (k + 1 + 1) :=
      Nat.mul_le_mul_right (k + 1 + 1) (by omega)
    omega

/-- Sum of interior pair-neighborhood cardinalities over triangles of $\tilde{G}_L$ for
$9 \le L$ in a $C_8$-free host $G$. -/
theorem sum_card_interiorTrianglePairNeighborhood_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {L : ℝ} (hL : 9 ≤ L) :
    ∑ T ∈ (fatGraph G L).cliqueFinset 3, #(interiorTrianglePairNeighborhood G L T) ≤
      Fintype.card V + 27 * (#((fatGraph G L).cliqueFinset 3)) ^ 2 := by
  let ℱ := (fatGraph G L).cliqueFinset 3
  have hov := sum_card_le_card_biUnion_add_sum_offDiag ℱ (interiorTrianglePairNeighborhood G L)
  have hbi : #(ℱ.biUnion (interiorTrianglePairNeighborhood G L)) ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hoff : ∑ p ∈ ℱ.offDiag,
      #(interiorTrianglePairNeighborhood G L p.1 ∩ interiorTrianglePairNeighborhood G L p.2) ≤
      27 * (#ℱ) ^ 2 := by
    calc ∑ p ∈ ℱ.offDiag,
          #(interiorTrianglePairNeighborhood G L p.1 ∩ interiorTrianglePairNeighborhood G L p.2)
        ≤ ∑ _ ∈ ℱ.offDiag, 27 := Finset.sum_le_sum fun p hp ↦
          card_inter_interiorTrianglePairNeighborhood_le G hfree hL
            (Finset.mem_offDiag.mp hp).1 (Finset.mem_offDiag.mp hp).2.1
            (Finset.mem_offDiag.mp hp).2.2
      _ = #ℱ.offDiag * 27 := by simp
      _ ≤ (#ℱ * #ℱ) * 27 := by
          rw [Finset.offDiag_card]; exact Nat.mul_le_mul_right 27 (Nat.sub_le _ _)
      _ = 27 * (#ℱ) ^ 2 := by ring
  exact hov.trans (Nat.add_le_add hbi hoff)

/-- **Lemma 2.4 (`lem:packing`)**: for every $\rho > 0$, there exist $C_\rho > 0$ and
$N_\rho \in \mathbb{N}$ such that for every finite vertex type $V$ with $N_\rho \le |V|$ and
every $C_8$-free simple graph $G$ on $V$,
$$\sum_{T \in \triangle(\tilde{G}_{\rho n})} |P_T| \le n + C_\rho.$$ -/
theorem exists_sum_card_trianglePairNeighborhood_le.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∃ Nρ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nρ ≤ Fintype.card V →
        (cycleGraph 8).Free G →
        ∑ T ∈ (fatGraph G (ρ * (Fintype.card V : ℝ))).cliqueFinset 3,
          (#(trianglePairNeighborhood G T) : ℝ) ≤
          (Fintype.card V : ℝ) + Cρ := by
  obtain ⟨C₂, hC₂_pos, hsq_all⟩ := exists_sum_sq_codegree_le_of_free_cycleGraph_eight.{u}
  let M : ℝ := C₂ / (2 * ρ ^ 2)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨4 * M ^ 2 + 1, by positivity, Nat.ceil (9 / ρ), fun {V} _ _ G _ hN hfree ↦ ?_⟩
  let n : ℝ := (Fintype.card V : ℝ)
  let L : ℝ := ρ * n
  have hn_ge : 9 / ρ ≤ n :=
    (Nat.le_ceil (9 / ρ)).trans (by dsimp only [n]; exact_mod_cast hN)
  have hL9 : 9 ≤ L := by
    dsimp [L]; have hmul := mul_le_mul_of_nonneg_left hn_ge hρ.le
    rwa [mul_div_cancel₀ _ hρ.ne'] at hmul
  have hsq : ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 ≤
      C₂ * n ^ 2 := by
    have hraw := hsq_all G hfree
    have heq : ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 =
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [pairCodegree_def]
    rw [heq]; exact hraw
  have hE_le : (#((fatGraph G L).edgeFinset) : ℝ) ≤ M :=
    card_edgeFinset_fatGraph_le_of_sum_sq_codegree G hρ hC₂_pos.le hsq
  let ℱ := (fatGraph G L).cliqueFinset 3
  have ht_le : (#ℱ : ℝ) ≤ M / 3 := by
    have hcast : 3 * (#ℱ : ℝ) ≤ (#((fatGraph G L).edgeFinset) : ℝ) := by
      exact_mod_cast three_mul_card_cliqueFinset_three_fatGraph_le G hfree (by linarith)
    linarith
  have hVstar_le : (#(activeFatVerts G L) : ℝ) ≤ 2 * M := by
    have hcast : (#(activeFatVerts G L) : ℝ) ≤ 2 * (#((fatGraph G L).edgeFinset) : ℝ) := by
      exact_mod_cast card_activeFatVerts_le_two_mul_card_edgeFinset G L
    linarith
  have hint_sum :
      ∑ T ∈ ℱ, (#(interiorTrianglePairNeighborhood G L T) : ℝ) ≤ n + 27 * (#ℱ : ℝ) ^ 2 := by
    have hcast : ((∑ T ∈ ℱ, #(interiorTrianglePairNeighborhood G L T) : ℕ) : ℝ) ≤
        ((Fintype.card V + 27 * (#ℱ) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast sum_card_interiorTrianglePairNeighborhood_le G hfree hL9
    rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hcast
    push_cast at hcast; exact hcast
  calc ∑ T ∈ ℱ, (#(trianglePairNeighborhood G T) : ℝ)
      ≤ ∑ T ∈ ℱ, ((#(interiorTrianglePairNeighborhood G L T) : ℝ) +
          (#(activeFatVerts G L) : ℝ)) := Finset.sum_le_sum fun T _ ↦ by
        exact_mod_cast card_trianglePairNeighborhood_le G L T
    _ = (∑ T ∈ ℱ, (#(interiorTrianglePairNeighborhood G L T) : ℝ)) +
          (#ℱ : ℝ) * (#(activeFatVerts G L) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 27 * (#ℱ : ℝ) ^ 2) + (M / 3) * (2 * M) := by
        have ht0 : 0 ≤ (#ℱ : ℝ) := Nat.cast_nonneg _
        have hv0 : 0 ≤ (#(activeFatVerts G L) : ℝ) := Nat.cast_nonneg _
        linarith [mul_le_mul ht_le hVstar_le hv0 (by positivity)]
    _ ≤ n + (27 * (M / 3) ^ 2 + (M / 3) * (2 * M)) := by
        have ht0 : 0 ≤ (#ℱ : ℝ) := Nat.cast_nonneg _
        have hsqt : (#ℱ : ℝ) ^ 2 ≤ (M / 3) ^ 2 := by nlinarith
        linarith
    _ ≤ n + (4 * M ^ 2 + 1) := by nlinarith

end PackingLemma

/-! ### 5. Equation (3) (`eq:fat-triangles`) -/

section EquationThree

private lemma sum_cube_le_cube_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 3 ≤ (∑ i ∈ s, f i) ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcube : f a ^ 3 + (∑ i ∈ s, f i) ^ 3 ≤ (f a + ∑ i ∈ s, f i) ^ 3 := by
      have hid : (f a + ∑ i ∈ s, f i) ^ 3 - (f a ^ 3 + (∑ i ∈ s, f i) ^ 3) =
          3 * f a * (∑ i ∈ s, f i) * (f a + ∑ i ∈ s, f i) := by ring
      have hnonneg : 0 ≤ 3 * f a * (∑ i ∈ s, f i) * (f a + ∑ i ∈ s, f i) := by positivity
      linarith
    linarith

/-- **Equation (3) (`eq:fat-triangles`)**: for every $\rho > 0$, there exist $C_\rho' > 0$ and
$N_\rho \in \mathbb{N}$ such that for every finite linearly ordered vertex type $V$ with
$N_\rho \le |V|$ and every $C_8$-free simple graph $G$ on $V$,
$$\sum_{T \text{ 3-fat}} F^\#(T) \le n^3 + C_\rho' n^2.$$ -/
theorem exists_sum_three_fat_chargedCount_le.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Cρ' : ℝ, 0 < Cρ' ∧ ∃ Nρ : ℕ,
      ∀ {V : Type u} [Fintype V] [LinearOrder V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        Nρ ≤ Fintype.card V →
        (cycleGraph 8).Free G →
        ∑ T ∈ (Finset.univ.powersetCard 3).filter
            (fun T ↦ IsIFat G (ρ * (Fintype.card V : ℝ)) T 3),
          (chargedCount G T : ℝ) ≤
          (Fintype.card V : ℝ) ^ 3 + Cρ' * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨Cρ, hCρ_pos, N₀, hpack⟩ := exists_sum_card_trianglePairNeighborhood_le.{u} hρ
  let Cρ' : ℝ := 3 * Cρ + 3 * Cρ ^ 2 + Cρ ^ 3
  refine ⟨Cρ', by positivity, max N₀ 1, fun {V} _ _ G _ hN hfree ↦ ?_⟩
  let n : ℝ := (Fintype.card V : ℝ)
  let L : ℝ := ρ * n
  have hn1 : (1 : ℝ) ≤ n := by
    dsimp only [n]; exact_mod_cast (le_max_right N₀ 1).trans hN
  let ℱ := (fatGraph G L).cliqueFinset 3
  have hfilt : (Finset.univ.powersetCard 3).filter (fun T ↦ IsIFat G L T 3) = ℱ :=
    filter_isIFat_three_eq_cliqueFinset_three G L
  rw [hfilt]
  have hstep1 :
      ∑ T ∈ ℱ, (chargedCount G T : ℝ) ≤
        ∑ T ∈ ℱ, (#(trianglePairNeighborhood G T) : ℝ) ^ 3 := by
    refine Finset.sum_le_sum fun T hT ↦ ?_
    have hT3 : #T = 3 := by rw [mem_cliqueFinset_iff, isNClique_iff] at hT; exact hT.2
    have havg0 : 0 ≤ tripleAvgCodegree G T := by
      rw [tripleAvgCodegree_def]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by norm_num)
    exact (chargedCount_le_tripleAvgCodegree_cube G T).trans
      (pow_le_pow_left₀ havg0 (tripleAvgCodegree_le_card_trianglePairNeighborhood G hT3) 3)
  have hstep2 :
      ∑ T ∈ ℱ, (#(trianglePairNeighborhood G T) : ℝ) ^ 3 ≤
        (∑ T ∈ ℱ, (#(trianglePairNeighborhood G T) : ℝ)) ^ 3 :=
    sum_cube_le_cube_sum ℱ (fun T ↦ (#(trianglePairNeighborhood G T) : ℝ))
      fun _ _ ↦ Nat.cast_nonneg _
  have hstep3 :
      (∑ T ∈ ℱ, (#(trianglePairNeighborhood G T) : ℝ)) ^ 3 ≤ (n + Cρ) ^ 3 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (hpack G ((le_max_left N₀ 1).trans hN) hfree) 3
  have hn_le_n2 : n ≤ n ^ 2 := by nlinarith
  have h1_le_n2 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
  have hterm2 : 3 * Cρ ^ 2 * n ≤ 3 * Cρ ^ 2 * n ^ 2 :=
    mul_le_mul_of_nonneg_left hn_le_n2 (by positivity)
  have hterm3 : Cρ ^ 3 ≤ Cρ ^ 3 * n ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left h1_le_n2 (by positivity : 0 ≤ Cρ ^ 3)
  have hpoly : (n + Cρ) ^ 3 ≤ n ^ 3 + Cρ' * n ^ 2 := by
    have hid : (n + Cρ) ^ 3 = n ^ 3 + (3 * Cρ * n ^ 2 + 3 * Cρ ^ 2 * n + Cρ ^ 3) := by ring
    dsimp only [Cρ']; linarith
  exact hstep1.trans (hstep2.trans (hstep3.trans hpoly))

end EquationThree

end Papers.arxiv_2607_03856
