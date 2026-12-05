module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam D. W. Clay, Tibor Jordán, "Removable
   trees and matchings in $k$-connected and $k$-edge-connected graphs", arXiv:2608.03643v1,
   https://arxiv.org/abs/2608.03643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03643.Defs

/-!
# Section 4: Submodular Cut Lemmas, Theorem 1.5(a), and Theorem 4.3 (`arXiv:2608.03643v1`)

This module formalizes the first part of Section 4 (*Removable matchings*) of Clay and Jordán,
*Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
(`arXiv:2608.03643v1`):

1. **Lemma 4.1** (, `isIsolated_induce_inter_of_minimal_cutDegree_eq`):
   submodular minimal-cut isolation lemma for non-removable induced edges.
2. **Lemma 4.2** (,
   `exists_removable_edge_in_induce`): existence of a removable edge inside an induced subgraph
   $G[U]$ under the degree condition $d_G(u) \ge k + \lceil (|V \setminus U| + 1) / 2 \rceil$.
3. **Theorem 1.5(a)** ((a),
   `exists_matching_isEdgeConnected_deleteEdges` and
   `exists_matching_isEdgeConnected_deleteEdges_of_minDegree`): every $k$-edge-connected graph on
   at least $2m$ vertices with $\delta(G) \ge k + m$ contains a removable matching of size $m$.
4. **Theorem 4.3** (,
   `card_degree_eq_ge_of_isMinEdgeConnected` and `card_degree_eq_ge_of_isMinVertexConnected`):
   every minimally $k$-(edge-)connected graph has at least $k + 1$ vertices of degree $k$.
-/

public section

namespace Papers.arxiv_2608_03643

open Finset SimpleGraph

variable {V : Type*}

/-! ### 1. Cut-Degree and Edge-Deletion Helpers -/

private lemma setDegree_compl_le_cutDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {u : V} (hu : u ∈ X) :
    setDegree G u Xᶜ ≤ cutDegree G X := by
  rw [cutDegree_eq_sum_setDegree_compl]
  exact Finset.single_le_sum (f := fun v ↦ setDegree G v Xᶜ) (fun _ _ ↦ Nat.zero_le _) hu

private lemma setDegree_eq_zero_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (X : Finset V) :
    setDegree G u X = 0 ↔ ∀ w ∈ X, ¬ G.Adj u w := by
  simp only [setDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_inter, mem_neighborFinset]
  tauto

private lemma setDegree_erase_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (X : Finset V) :
    setDegree G u (X.erase u) = setDegree G u X := by
  rw [setDegree_def, setDegree_def]
  congr 1
  ext w
  simp only [mem_inter, mem_neighborFinset, mem_erase]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.ne', h2⟩⟩

private lemma sum_unitPairCapacity_eq_setDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (W : Finset V) :
    ∑ w ∈ W, G.unitPairCapacity s(w, z) = setDegree G z W := by
  rw [setDegree_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [G.unitPairCapacity_mk, G.adj_comm]

private lemma cutDegree_add_setDegree_eq_cutDegree_erase_add_setDegree_compl
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {u : V} (hu : u ∈ A) :
    cutDegree G A + setDegree G u A = cutDegree G (A.erase u) + setDegree G u Aᶜ := by
  have h1 := TauCeti.pairCutCapacity_insert_add_two_sum G.unitPairCapacity
    (W := A.erase u) (z := u) (Finset.notMem_erase u A)
  rw [Finset.insert_erase hu, ← cutDegree_eq_pairCutCapacity, ← cutDegree_eq_pairCutCapacity,
    ← cutDegree_eq_pairCutCapacity, cutDegree_singleton, sum_unitPairCapacity_eq_setDegree,
    setDegree_erase_self, ← setDegree_add_setDegree_compl G u A] at h1
  omega

private lemma edgeBoundaryFinset_deleteEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (M : Set (Sym2 V))).Adj] (X : Finset V) :
    (G.deleteEdges (M : Set (Sym2 V))).edgeBoundaryFinset X = G.edgeBoundaryFinset X \ M := by
  ext e
  simp only [mem_edgeBoundaryFinset_iff, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe,
    Finset.mem_sdiff]
  tauto

private lemma edgeBoundaryFinset_deleteEdges_singleton [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V)
    [DecidableRel (G.deleteEdges {e}).Adj] (X : Finset V) :
    (G.deleteEdges {e}).edgeBoundaryFinset X = (G.edgeBoundaryFinset X).erase e := by
  ext p
  simp only [mem_edgeBoundaryFinset_iff, edgeSet_deleteEdges, Set.mem_singleton_iff,
    Set.mem_sdiff, Finset.mem_erase]
  tauto

private lemma exists_cut_of_not_isEdgeConnected_deleteEdges_singleton
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsEdgeConnected k) {u w : V}
    (hnot : ¬ (G.deleteEdges {s(u, w)}).IsEdgeConnected k) :
    ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ cutDegree G X = k ∧ w ∈ X ∧ u ∉ X := by
  classical
  rw [isEdgeConnected_iff_forall_cutDegree] at hG hnot
  push Not at hnot
  obtain ⟨Y, hYne, hYc, hlt⟩ := hnot
  have hGY : k ≤ cutDegree G Y := hG Y hYne hYc
  have hEq_bdy : (G.deleteEdges {s(u, w)}).edgeBoundaryFinset Y =
      (G.edgeBoundaryFinset Y).erase s(u, w) :=
    edgeBoundaryFinset_deleteEdges_singleton G s(u, w) Y
  have hmem : s(u, w) ∈ G.edgeBoundaryFinset Y := by
    by_contra hnotMem
    have hEq : cutDegree (G.deleteEdges {s(u, w)}) Y = cutDegree G Y := by
      rw [cutDegree_def, cutDegree_def, hEq_bdy, Finset.erase_eq_of_notMem hnotMem]
    omega
  have hadd : cutDegree (G.deleteEdges {s(u, w)}) Y + 1 = cutDegree G Y := by
    rw [cutDegree_def, cutDegree_def, hEq_bdy, Finset.card_erase_add_one hmem]
  have hYk : cutDegree G Y = k := by omega
  obtain ⟨_, (⟨huY, hwY⟩ | ⟨hwY, huY⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hmem
  · refine ⟨Yᶜ, hYc, ?_, ?_, mem_compl.mpr hwY, by simpa using huY⟩
    · rwa [compl_compl]
    · rw [cutDegree_compl, hYk]
  · exact ⟨Y, hYne, hYc, hYk, hwY, huY⟩

/-! ### 2. Lemma 4.1 and Lemma 4.2 -/

/-- **Lemma 4.1** (, Section 4, p. 8): let $G = (V, E)$ be a finite
$k$-edge-connected simple graph and $U \subseteq V$. Suppose $G - e$ is not $k$-edge-connected for
every $e \in E(G[U])$, and let $A \subsetneq V$ be a minimal nonempty proper vertex set subject to
$d_G(A) = k$ and the existence of an edge of $G[U]$ between $A$ and $V \setminus A$. Then every
vertex $u \in A \cap U$ is isolated in $G[A \cap U]$ (in particular, for every edge
$uv \in E(G[U])$ with $u \in A \cap U$ and $v \in A^c \cap U$, the vertex $u$ is isolated in
$G[A \cap U]$). -/
theorem isIsolated_induce_inter_of_minimal_cutDegree_eq
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsEdgeConnected k) {U A : Finset V}
    (hno : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).IsEdgeConnected k)
    (hAk : cutDegree G A = k)
    (hmin : ∀ A' : Finset V, A'.Nonempty → A' ⊂ A → cutDegree G A' = k →
      ∀ x ∈ A' ∩ U, ∀ y ∈ A'ᶜ ∩ U, ¬ G.Adj x y)
    {u w : V} (huA : u ∈ A ∩ U) (hwA : w ∈ A ∩ U) :
    ¬ G.Adj u w := by
  intro huw
  obtain ⟨hu_in_A, hu_in_U⟩ := mem_inter.mp huA
  obtain ⟨hw_in_A, hw_in_U⟩ := mem_inter.mp hwA
  obtain ⟨X, _, hXc, hXk, hwX, huX⟩ :=
    exists_cut_of_not_isEdgeConnected_deleteEdges_singleton hG (hno u hu_in_U w hw_in_U huw)
  have hAXc : (A ∪ X)ᶜ.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hsub : Xᶜ ⊆ A := by
      intro z hz
      by_contra hzA
      have hmem : z ∈ (A ∪ X)ᶜ := by
        rw [mem_compl, mem_union, not_or]
        exact ⟨hzA, mem_compl.mp hz⟩
      rw [hnot] at hmem
      exact notMem_empty z hmem
    have hssub : Xᶜ ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun hEq ↦ (mem_compl.mp (hEq ▸ hw_in_A)) hwX⟩
    exact hmin Xᶜ hXc hssub (by rw [cutDegree_compl, hXk])
      u (mem_inter.mpr ⟨mem_compl.mpr huX, hu_in_U⟩)
      w (mem_inter.mpr ⟨by simpa using hwX, hw_in_U⟩) huw
  have hAiX_ne : (A ∩ X).Nonempty := ⟨w, mem_inter.mpr ⟨hw_in_A, hwX⟩⟩
  have hAiX_c : (A ∩ X)ᶜ.Nonempty := ⟨u, mem_compl.mpr fun h ↦ huX (mem_inter.mp h).2⟩
  have hAuX_ne : (A ∪ X).Nonempty := ⟨w, mem_union.mpr (Or.inl hw_in_A)⟩
  have hle1 : k ≤ cutDegree G (A ∩ X) :=
    isEdgeConnected_iff_forall_cutDegree.mp hG (A ∩ X) hAiX_ne hAiX_c
  have hle2 : k ≤ cutDegree G (A ∪ X) :=
    isEdgeConnected_iff_forall_cutDegree.mp hG (A ∪ X) hAuX_ne hAXc
  have hsubmod := cutDegree_inter_add_cutDegree_union_le G A X
  have hAiX_k : cutDegree G (A ∩ X) = k := by omega
  have hAiX_ssub : A ∩ X ⊂ A := Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_left, fun hEq ↦ huX (mem_inter.mp (hEq.symm ▸ hu_in_A)).2⟩
  exact hmin (A ∩ X) hAiX_ne hAiX_ssub hAiX_k
    w (mem_inter.mpr ⟨mem_inter.mpr ⟨hw_in_A, hwX⟩, hw_in_U⟩)
    u (mem_inter.mpr ⟨mem_compl.mpr fun h ↦ huX (mem_inter.mp h).2, hu_in_U⟩) huw.symm

private lemma exists_minimal_subset_cutDegree_eq
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {U C : Finset V} (hCk : cutDegree G C = k)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ C ∩ U) (hv₀ : v₀ ∈ Cᶜ ∩ U) (huv₀ : G.Adj u₀ v₀) :
    ∃ A : Finset V, A ⊆ C ∧ cutDegree G A = k ∧
      (∃ u ∈ A ∩ U, ∃ v ∈ Aᶜ ∩ U, G.Adj u v) ∧
      ∀ A' : Finset V, A'.Nonempty → A' ⊂ A → cutDegree G A' = k →
        ∀ x ∈ A' ∩ U, ∀ y ∈ A'ᶜ ∩ U, ¬ G.Adj x y := by
  suffices ∀ n : ℕ, ∀ C : Finset V, #C = n → cutDegree G C = k →
      (∃ u₀ ∈ C ∩ U, ∃ v₀ ∈ Cᶜ ∩ U, G.Adj u₀ v₀) →
      ∃ A : Finset V, A ⊆ C ∧ cutDegree G A = k ∧
        (∃ u ∈ A ∩ U, ∃ v ∈ Aᶜ ∩ U, G.Adj u v) ∧
        ∀ A' : Finset V, A'.Nonempty → A' ⊂ A → cutDegree G A' = k →
          ∀ x ∈ A' ∩ U, ∀ y ∈ A'ᶜ ∩ U, ¬ G.Adj x y from
    this #C C rfl hCk ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hcard hCk hex
    by_cases hmin : ∀ A' : Finset V, A'.Nonempty → A' ⊂ C → cutDegree G A' = k →
        ∀ x ∈ A' ∩ U, ∀ y ∈ A'ᶜ ∩ U, ¬ G.Adj x y
    · exact ⟨C, Subset.rfl, hCk, hex, hmin⟩
    · push Not at hmin
      obtain ⟨A', _, hssub, hA'k, x, hx, y, hy, hxy⟩ := hmin
      have hlt : #A' < n := hcard ▸ Finset.card_lt_card hssub
      obtain ⟨A, hAA', hAk, hexA, hminA⟩ := ih #A' hlt A' rfl hA'k ⟨x, hx, y, hy, hxy⟩
      exact ⟨A, hAA'.trans hssub.subset, hAk, hexA, hminA⟩

private lemma exists_subset_isolated_of_cutDegree_eq
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsEdgeConnected k) {U C : Finset V}
    (hno : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).IsEdgeConnected k)
    (hCk : cutDegree G C = k)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ C ∩ U) (hv₀ : v₀ ∈ Cᶜ ∩ U) (huv₀ : G.Adj u₀ v₀) :
    ∃ A : Finset V, A ⊆ C ∧ cutDegree G A = k ∧
      ∃ u ∈ A ∩ U, (∃ v ∈ Aᶜ ∩ U, G.Adj u v) ∧ ∀ w ∈ A ∩ U, ¬ G.Adj u w := by
  obtain ⟨A, hAC, hAk, ⟨u, huA, v, hvA, huv⟩, hmin⟩ :=
    exists_minimal_subset_cutDegree_eq hCk hu₀ hv₀ huv₀
  refine ⟨A, hAC, hAk, u, huA, ⟨v, hvA, huv⟩, fun w hwA ↦ ?_⟩
  exact isIsolated_induce_inter_of_minimal_cutDegree_eq hG hno hAk hmin huA hwA

/-- **Lemma 4.2** (, Section 4, p. 9): let
$G = (V, E)$ be a finite $k$-edge-connected simple graph and $U \subseteq V$. Suppose $E(G[U])$ is
nonempty and $d_G(u) \ge k + \lceil (|V \setminus U| + 1) / 2 \rceil$ for every $u \in U$. Then
$G[U]$ contains an edge $e = xy$ such that $G - e$ is $k$-edge-connected. -/
theorem exists_removable_edge_in_induce
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsEdgeConnected k) {U : Finset V}
    {u₀ v₀ : V} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ U) (huv₀ : G.Adj u₀ v₀)
    (hdeg : ∀ u ∈ U, k + (#Uᶜ + 2) / 2 ≤ G.degree u) :
    ∃ x ∈ U, ∃ y ∈ U, G.Adj x y ∧ (G.deleteEdges {s(x, y)}).IsEdgeConnected k := by
  by_contra hnot
  have hno : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).IsEdgeConnected k :=
    fun x hx y hy hxy hconn ↦ hnot ⟨x, hx, y, hy, hxy, hconn⟩
  obtain ⟨X, _, _, hXk, hv₀X, hu₀X⟩ :=
    exists_cut_of_not_isEdgeConnected_deleteEdges_singleton hG (hno u₀ hu₀ v₀ hv₀ huv₀)
  have hpart : #(X \ U) + #(Xᶜ \ U) = #Uᶜ := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_compl_right.mono sdiff_subset sdiff_subset)]
    congr 1
    ext z
    simp only [mem_union, mem_sdiff, mem_compl]
    tauto
  have hexC : ∃ C : Finset V, cutDegree G C = k ∧ #(C \ U) ≤ #Uᶜ / 2 ∧
      ∃ a ∈ C ∩ U, ∃ b ∈ Cᶜ ∩ U, G.Adj a b := by
    by_cases hle : #(X \ U) ≤ #Uᶜ / 2
    · exact ⟨X, hXk, hle, v₀, mem_inter.mpr ⟨hv₀X, hv₀⟩,
        u₀, mem_inter.mpr ⟨mem_compl.mpr hu₀X, hu₀⟩, huv₀.symm⟩
    · refine ⟨Xᶜ, by rw [cutDegree_compl, hXk], by omega,
        u₀, mem_inter.mpr ⟨mem_compl.mpr hu₀X, hu₀⟩,
        v₀, mem_inter.mpr ⟨by simpa using hv₀X, hv₀⟩, huv₀⟩
  obtain ⟨C, hCk, hCU, a, ha, b, hb, hab⟩ := hexC
  obtain ⟨A, hAC, hAk, u, huAU, _, hiso⟩ :=
    exists_subset_isolated_of_cutDegree_eq hG hno hCk ha hb hab
  obtain ⟨huA, huU⟩ := mem_inter.mp huAU
  have hdeg_u := hdeg u huU
  have hiso_deg : setDegree G u (A ∩ U) = 0 := (setDegree_eq_zero_iff G u (A ∩ U)).mpr hiso
  have hdisj_AU : Disjoint (A ∩ U) (A \ U) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (mem_sdiff.mp hz2).2 (mem_inter.mp hz1).2
  have hAU_eq : (A ∩ U) ∪ (A \ U) = A := by
    ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hA_split : setDegree G u A = setDegree G u (A ∩ U) + setDegree G u (A \ U) := by
    rw [← setDegree_add_setDegree_disjoint G u hdisj_AU, hAU_eq]
  have hAU_le : setDegree G u (A \ U) ≤ #Uᶜ / 2 :=
    (setDegree_le_card G u (A \ U)).trans
      ((Finset.card_le_card (sdiff_subset_sdiff hAC Subset.rfl)).trans hCU)
  have hAc_le : setDegree G u Aᶜ ≤ k := hAk ▸ setDegree_compl_le_cutDegree G huA
  have htot := setDegree_add_setDegree_compl G u A
  omega

/-! ### 3. Theorem 1.5(a): Removable Matchings of Size $m$ in $k$-Edge-Connected Graphs -/

private def edgeEndpts [Fintype V] [DecidableEq V] (e : Sym2 V) : Finset V :=
  Finset.univ.filter (· ∈ e)

private lemma mem_edgeEndpts_iff [Fintype V] [DecidableEq V] {e : Sym2 V} {v : V} :
    v ∈ edgeEndpts e ↔ v ∈ e := by
  simp [edgeEndpts]

private lemma edgeEndpts_mk [Fintype V] [DecidableEq V] (x y : V) :
    edgeEndpts s(x, y) = {x, y} := by
  ext v
  simp [edgeEndpts]

private lemma card_edgeEndpts_of_mem_edgeSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    #(edgeEndpts e) = 2 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : G.Adj x y := he
    rw [edgeEndpts_mk, Finset.card_pair hadj.ne]

private lemma matchingVertFinset_eq_biUnion [Fintype V] [DecidableEq V] (M : Finset (Sym2 V)) :
    matchingVertFinset M = M.biUnion edgeEndpts := by
  ext v
  simp [mem_matchingVertFinset_iff, mem_edgeEndpts_iff]

private lemma pairwiseDisjoint_edgeEndpts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) :
    (M : Set (Sym2 V)).PairwiseDisjoint edgeEndpts := by
  obtain ⟨_, hdisj⟩ := isMatchingEdgeSet_iff.mp hM
  intro e₁ he₁ e₂ he₂ hne
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
  exact hdisj e₁ he₁ e₂ he₂ v (mem_edgeEndpts_iff.mp hv₁) (mem_edgeEndpts_iff.mp hv₂)

/-- The vertex set $V(M)$ of a matching $M$ in a simple graph $G$ has cardinality $2 |M|$
(Section 4, p. 9, proof of Theorem 1.5(a)). -/
theorem card_matchingVertFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) :
    #(matchingVertFinset M) = 2 * #M := by
  obtain ⟨hsub, _⟩ := isMatchingEdgeSet_iff.mp hM
  rw [matchingVertFinset_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_edgeEndpts hM)]
  have hsum : ∑ e ∈ M, #(edgeEndpts e) = ∑ _ ∈ M, 2 :=
    Finset.sum_congr rfl fun e he ↦ card_edgeEndpts_of_mem_edgeSet (hsub he)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma notMem_of_notMem_matchingVertFinset [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} {z : V} (hz : z ∉ matchingVertFinset M) (w : V) :
    s(z, w) ∉ M := by
  intro hmem
  exact hz (mem_matchingVertFinset_iff.mpr ⟨s(z, w), hmem, Sym2.mem_mk_left z w⟩)

private lemma setDegree_deleteEdges_of_notMem_matchingVertFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (M : Set (Sym2 V))).Adj]
    {z : V} (hz : z ∉ matchingVertFinset M) (Y : Finset V) :
    setDegree (G.deleteEdges (M : Set (Sym2 V))) z Y = setDegree G z Y := by
  rw [setDegree_def, setDegree_def]
  congr 1
  ext w
  simp only [mem_inter, mem_neighborFinset, deleteEdges_adj, Finset.mem_coe,
    notMem_of_notMem_matchingVertFinset hz w, not_false_eq_true, and_true]

private lemma degree_deleteEdges_of_notMem_matchingVertFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (M : Set (Sym2 V))).Adj]
    {z : V} (hz : z ∉ matchingVertFinset M) :
    (G.deleteEdges (M : Set (Sym2 V))).degree z = G.degree z := by
  rw [← setDegree_univ, ← setDegree_univ G z,
    setDegree_deleteEdges_of_notMem_matchingVertFinset G M hz Finset.univ]

private lemma setDegree_le_setDegree_deleteEdges_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    [DecidableRel (G.deleteEdges (M : Set (Sym2 V))).Adj]
    (hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂)
    (z : V) (Y : Finset V) :
    setDegree G z Y ≤ setDegree (G.deleteEdges (M : Set (Sym2 V))) z Y + 1 := by
  rw [setDegree_def, setDegree_def]
  set A := (G.deleteEdges (M : Set (Sym2 V))).neighborFinset z ∩ Y
  set B := (G.neighborFinset z ∩ Y).filter fun w ↦ s(z, w) ∈ M
  have hsub : G.neighborFinset z ∩ Y ⊆ A ∪ B := by
    intro w hw
    obtain ⟨hwN, hwY⟩ := mem_inter.mp hw
    have hadj : G.Adj z w := (G.mem_neighborFinset z w).mp hwN
    by_cases hM : s(z, w) ∈ M
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw, hM⟩))
    · refine mem_union.mpr (Or.inl (mem_inter.mpr ⟨?_, hwY⟩))
      exact ((G.deleteEdges (M : Set (Sym2 V))).mem_neighborFinset z w).mpr
        (deleteEdges_adj.mpr ⟨hadj, hM⟩)
  have hB_le : #B ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    obtain ⟨hw₁_inter, hw₁_M⟩ := mem_filter.mp hw₁
    obtain ⟨hw₂_inter, hw₂_M⟩ := mem_filter.mp hw₂
    have hadj₁ : G.Adj z w₁ := (G.mem_neighborFinset z w₁).mp (mem_inter.mp hw₁_inter).1
    have hEq : s(z, w₁) = s(z, w₂) :=
      hdisj s(z, w₁) hw₁_M s(z, w₂) hw₂_M z (Sym2.mem_mk_left z w₁) (Sym2.mem_mk_left z w₂)
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, hw12⟩ | ⟨_, hzw₁⟩
    · exact hw12
    · exact absurd hzw₁.symm hadj₁.ne
  calc #(G.neighborFinset z ∩ Y) ≤ #(A ∪ B) := Finset.card_le_card hsub
    _ ≤ #A + #B := Finset.card_union_le A B
    _ ≤ #A + 1 := Nat.add_le_add_left hB_le #A

private lemma isMatchingEdgeSet_insert_of_notMem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M)
    {x y : V} (hx : x ∉ matchingVertFinset M) (hy : y ∉ matchingVertFinset M) (hxy : G.Adj x y) :
    IsMatchingEdgeSet G (insert s(x, y) M) ∧ #(insert s(x, y) M) = #M + 1 := by
  obtain ⟨hsub, hdisj⟩ := isMatchingEdgeSet_iff.mp hM
  have hnotMem : s(x, y) ∉ M := notMem_of_notMem_matchingVertFinset hx y
  refine ⟨isMatchingEdgeSet_iff.mpr ⟨?_, ?_⟩, Finset.card_insert_of_notMem hnotMem⟩
  · intro e he
    rcases mem_insert.mp he with rfl | heM
    · exact hxy
    · exact hsub heM
  · intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    rcases mem_insert.mp he₁ with rfl | he₁M <;> rcases mem_insert.mp he₂ with rfl | he₂M
    · rfl
    · exfalso
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact hx (mem_matchingVertFinset_iff.mpr ⟨e₂, he₂M, hv₂⟩)
      · exact hy (mem_matchingVertFinset_iff.mpr ⟨e₂, he₂M, hv₂⟩)
    · exfalso
      rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
      · exact hx (mem_matchingVertFinset_iff.mpr ⟨e₁, he₁M, hv₁⟩)
      · exact hy (mem_matchingVertFinset_iff.mpr ⟨e₁, he₁M, hv₁⟩)
    · exact hdisj e₁ he₁M e₂ he₂M v hv₁ hv₂

private lemma setDegree_matchingVertFinset_eq_sum_edgeEndpts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M)
    (u : V) :
    setDegree G u (matchingVertFinset M) = ∑ e ∈ M, setDegree G u (edgeEndpts e) := by
  rw [setDegree_def, matchingVertFinset_eq_biUnion, Finset.inter_biUnion]
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ G.neighborFinset u ∩ edgeEndpts e) := by
    intro e₁ he₁ e₂ he₂ hne
    exact (pairwiseDisjoint_edgeEndpts hM he₁ he₂ hne).mono inter_subset_right inter_subset_right
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun e _ ↦ (setDegree_def G u (edgeEndpts e)).symm

private lemma exists_edge_in_matching_adj_pair [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M)
    (hindep : ∀ a ∉ matchingVertFinset M, ∀ b ∉ matchingVertFinset M, ¬ G.Adj a b)
    {u v : V} (hu : u ∉ matchingVertFinset M) (hv : v ∉ matchingVertFinset M)
    (hsum : 2 * #M < G.degree u + G.degree v) :
    ∃ x y : V, s(x, y) ∈ M ∧ G.Adj u x ∧ G.Adj v y := by
  have hdeg_eq : ∀ a ∉ matchingVertFinset M,
      G.degree a = setDegree G a (matchingVertFinset M) := by
    intro a ha
    rw [← card_neighborFinset_eq_degree, setDegree_def]
    congr 1
    ext w
    simp only [mem_inter, mem_neighborFinset]
    exact ⟨fun haw ↦ ⟨haw, by_contra fun hw ↦ hindep a ha w hw haw⟩, fun h ↦ h.1⟩
  have hsum_eq : G.degree u + G.degree v =
      ∑ e ∈ M, (setDegree G u (edgeEndpts e) + setDegree G v (edgeEndpts e)) := by
    rw [hdeg_eq u hu, hdeg_eq v hv, setDegree_matchingVertFinset_eq_sum_edgeEndpts hM u,
      setDegree_matchingVertFinset_eq_sum_edgeEndpts hM v, ← Finset.sum_add_distrib]
  have hlt_sum : ∑ _ ∈ M, 2 <
      ∑ e ∈ M, (setDegree G u (edgeEndpts e) + setDegree G v (edgeEndpts e)) := by
    rwa [Finset.sum_const, smul_eq_mul, mul_comm, ← hsum_eq]
  obtain ⟨e, heM, hlt_e⟩ := Finset.exists_lt_of_sum_lt hlt_sum
  induction e using Sym2.inductionOn with
  | _ x₀ y₀ =>
    rw [edgeEndpts_mk] at hlt_e
    have hx₀y₀ : G.Adj x₀ y₀ := (isMatchingEdgeSet_iff.mp hM).1 heM
    have hcard_pair : #({x₀, y₀} : Finset V) = 2 := Finset.card_pair hx₀y₀.ne
    have hle_u : setDegree G u {x₀, y₀} ≤ 2 :=
      hcard_pair ▸ setDegree_le_card G u {x₀, y₀}
    have hle_v : setDegree G v {x₀, y₀} ≤ 2 :=
      hcard_pair ▸ setDegree_le_card G v {x₀, y₀}
    have hadj_of_ge_one : ∀ a : V, 1 ≤ setDegree G a {x₀, y₀} → G.Adj a x₀ ∨ G.Adj a y₀ := by
      intro a ha
      rw [setDegree_def, Finset.one_le_card] at ha
      obtain ⟨w, hw⟩ := ha
      obtain ⟨hwN, hwP⟩ := mem_inter.mp hw
      have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hwN
      rcases mem_insert.mp hwP with rfl | hwP'
      · exact Or.inl haw
      · rw [mem_singleton.mp hwP'] at haw
        exact Or.inr haw
    have hadj_of_eq_two : ∀ a : V, setDegree G a {x₀, y₀} = 2 → G.Adj a x₀ ∧ G.Adj a y₀ := by
      intro a ha
      have hEq : G.neighborFinset a ∩ {x₀, y₀} = {x₀, y₀} :=
        Finset.eq_of_subset_of_card_le inter_subset_right
          (by rw [← setDegree_def, ha, hcard_pair])
      have hx₀ : x₀ ∈ G.neighborFinset a ∩ {x₀, y₀} := by
        rw [hEq]; exact mem_insert_self x₀ {y₀}
      have hy₀ : y₀ ∈ G.neighborFinset a ∩ {x₀, y₀} := by
        rw [hEq]; exact mem_insert_of_mem (mem_singleton_self y₀)
      exact ⟨(G.mem_neighborFinset a x₀).mp (mem_inter.mp hx₀).1,
        (G.mem_neighborFinset a y₀).mp (mem_inter.mp hy₀).1⟩
    have hcases : (setDegree G u {x₀, y₀} = 2 ∧ 1 ≤ setDegree G v {x₀, y₀}) ∨
        (setDegree G v {x₀, y₀} = 2 ∧ 1 ≤ setDegree G u {x₀, y₀}) := by omega
    rcases hcases with ⟨hu2, hv1⟩ | ⟨hv2, hu1⟩
    · obtain ⟨hux₀, huy₀⟩ := hadj_of_eq_two u hu2
      rcases hadj_of_ge_one v hv1 with hvx₀ | hvy₀
      · exact ⟨y₀, x₀, by rwa [Sym2.eq_swap], huy₀, hvx₀⟩
      · exact ⟨x₀, y₀, heM, hux₀, hvy₀⟩
    · obtain ⟨hvx₀, hvy₀⟩ := hadj_of_eq_two v hv2
      rcases hadj_of_ge_one u hu1 with hux₀ | huy₀
      · exact ⟨x₀, y₀, heM, hux₀, hvy₀⟩
      · exact ⟨y₀, x₀, by rwa [Sym2.eq_swap], huy₀, hvx₀⟩

private lemma pair_disjoint_of_notMem_matchingVertFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M)
    {x y u v : V} (hxyM : s(x, y) ∈ M)
    (hu : u ∉ matchingVertFinset M) (hv : v ∉ matchingVertFinset M) (huv : u ≠ v) :
    ∀ e₁ ∈ ({s(u, x), s(v, y)} : Finset (Sym2 V)),
      ∀ e₂ ∈ ({s(u, x), s(v, y)} : Finset (Sym2 V)),
        ∀ z : V, z ∈ e₁ → z ∈ e₂ → e₁ = e₂ := by
  have hxW : x ∈ matchingVertFinset M :=
    mem_matchingVertFinset_iff.mpr ⟨s(x, y), hxyM, Sym2.mem_mk_left x y⟩
  have hyW : y ∈ matchingVertFinset M :=
    mem_matchingVertFinset_iff.mpr ⟨s(x, y), hxyM, Sym2.mem_mk_right x y⟩
  have hxy_adj : G.Adj x y := (isMatchingEdgeSet_iff.mp hM).1 hxyM
  have hno_share : ∀ z : V, ¬ (z ∈ s(u, x) ∧ z ∈ s(v, y)) := by
    rintro z ⟨hz1, hz2⟩
    rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hz2 with h1 | h2
    · exact huv h1
    · exact hu (h2 ▸ hyW)
    · exact hv (h1 ▸ hxW)
    · exact hxy_adj.ne h2
  intro e₁ he₁ e₂ he₂ z hz₁ hz₂
  simp only [mem_insert, mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · rfl
  · exact (hno_share z ⟨hz₁, hz₂⟩).elim
  · exact (hno_share z ⟨hz₂, hz₁⟩).elim
  · rfl

private lemma isMatchingEdgeSet_augment_pair [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M)
    {x y u v : V} (hxyM : s(x, y) ∈ M)
    (hu : u ∉ matchingVertFinset M) (hv : v ∉ matchingVertFinset M) (huv : u ≠ v)
    (hux : G.Adj u x) (hvy : G.Adj v y) :
    let M' := insert s(u, x) (insert s(v, y) (M.erase s(x, y)))
    IsMatchingEdgeSet G M' ∧ #M' = #M + 1 := by
  obtain ⟨hsub, hdisj⟩ := isMatchingEdgeSet_iff.mp hM
  have hyW : y ∈ matchingVertFinset M :=
    mem_matchingVertFinset_iff.mpr ⟨s(x, y), hxyM, Sym2.mem_mk_right x y⟩
  have hux_not_M : ∀ e ∈ M.erase s(x, y), ∀ z : V, ¬ (z ∈ s(u, x) ∧ z ∈ e) := by
    rintro e he z ⟨hz1, hz2⟩
    obtain ⟨hne, heM⟩ := mem_erase.mp he
    rcases Sym2.mem_iff.mp hz1 with hzu | hzx
    · exact hu (mem_matchingVertFinset_iff.mpr ⟨e, heM, hzu ▸ hz2⟩)
    · exact hne (hdisj e heM s(x, y) hxyM z hz2 (hzx ▸ Sym2.mem_mk_left x y))
  have hvy_not_M : ∀ e ∈ M.erase s(x, y), ∀ z : V, ¬ (z ∈ s(v, y) ∧ z ∈ e) := by
    rintro e he z ⟨hz1, hz2⟩
    obtain ⟨hne, heM⟩ := mem_erase.mp he
    rcases Sym2.mem_iff.mp hz1 with hzv | hzy
    · exact hv (mem_matchingVertFinset_iff.mpr ⟨e, heM, hzv ▸ hz2⟩)
    · exact hne (hdisj e heM s(x, y) hxyM z hz2 (hzy ▸ Sym2.mem_mk_right x y))
  have hpair_disj := pair_disjoint_of_notMem_matchingVertFinset hM hxyM hu hv huv
  have hux_ne_vy : s(u, x) ≠ s(v, y) := by
    intro hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact hu (h1 ▸ hyW)
  have hvy_notMem : s(v, y) ∉ M.erase s(x, y) :=
    fun h ↦ hvy_not_M s(v, y) h v ⟨Sym2.mem_mk_left v y, Sym2.mem_mk_left v y⟩
  have hux_notMem : s(u, x) ∉ insert s(v, y) (M.erase s(x, y)) := by
    rw [mem_insert, not_or]
    exact ⟨hux_ne_vy,
      fun h ↦ hux_not_M s(u, x) h u ⟨Sym2.mem_mk_left u x, Sym2.mem_mk_left u x⟩⟩
  refine ⟨isMatchingEdgeSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he'
    · exact hux
    · rcases mem_insert.mp he' with rfl | he''
      · exact hvy
      · exact hsub (erase_subset _ _ he'')
  · intro e₁ he₁ e₂ he₂ z hz₁ hz₂
    rcases mem_insert.mp he₁ with rfl | he₁' <;> rcases mem_insert.mp he₂ with rfl | he₂'
    · rfl
    · rcases mem_insert.mp he₂' with rfl | he₂''
      · exact hpair_disj s(u, x) (by simp) s(v, y) (by simp) z hz₁ hz₂
      · exact (hux_not_M e₂ he₂'' z ⟨hz₁, hz₂⟩).elim
    · rcases mem_insert.mp he₁' with rfl | he₁''
      · exact hpair_disj s(v, y) (by simp) s(u, x) (by simp) z hz₁ hz₂
      · exact (hux_not_M e₁ he₁'' z ⟨hz₂, hz₁⟩).elim
    · rcases mem_insert.mp he₁' with rfl | he₁'' <;> rcases mem_insert.mp he₂' with rfl | he₂''
      · rfl
      · exact (hvy_not_M e₂ he₂'' z ⟨hz₁, hz₂⟩).elim
      · exact (hvy_not_M e₁ he₁'' z ⟨hz₂, hz₁⟩).elim
      · exact hdisj e₁ (erase_subset _ _ he₁'') e₂ (erase_subset _ _ he₂'') z hz₁ hz₂
  · rw [Finset.card_insert_of_notMem hux_notMem, Finset.card_insert_of_notMem hvy_notMem]
    have hcard_erase := Finset.card_erase_add_one hxyM
    omega

private lemma isEdgeConnected_deleteEdges_augment_pair [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hdeg : ∀ z : V, k + m ≤ G.degree z)
    {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) (hs : #M < m)
    (hindep : ∀ a ∉ matchingVertFinset M, ∀ b ∉ matchingVertFinset M, ¬ G.Adj a b)
    {x y u v : V} (hxyM : s(x, y) ∈ M)
    (hu : u ∉ matchingVertFinset M) (hv : v ∉ matchingVertFinset M) (huv : u ≠ v) :
    (G.deleteEdges
      ((insert s(u, x) (insert s(v, y) (M.erase s(x, y))) : Finset (Sym2 V)) :
        Set (Sym2 V))).IsEdgeConnected k := by
  classical
  set W := matchingVertFinset M
  set U := Wᶜ
  set H := G.deleteEdges (M : Set (Sym2 V))
  set P : Finset (Sym2 V) := {s(u, x), s(v, y)}
  set H' := H.deleteEdges (P : Set (Sym2 V))
  have hM_disj := (isMatchingEdgeSet_iff.mp hM).2
  have hP_disj := pair_disjoint_of_notMem_matchingVertFinset hM hxyM hu hv huv
  have hW_card : #W = 2 * #M := card_matchingVertFinset hM
  have hcut_ge_of_inter_le : ∀ X : Finset V, X.Nonempty → #(X ∩ W) ≤ m - 1 →
      k ≤ cutDegree H' X := by
    intro X hXne hXW
    by_cases hXU : (X ∩ U).Nonempty
    · obtain ⟨z, hzXU⟩ := hXU
      obtain ⟨hzX, hzU⟩ := mem_inter.mp hzXU
      have hzW : z ∉ W := mem_compl.mp hzU
      have hsub_X : G.neighborFinset z ∩ X ⊆ X ∩ W := by
        intro w hw
        obtain ⟨hwN, hwX⟩ := mem_inter.mp hw
        have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp hwN
        have hwW : w ∈ W := by
          by_contra hwW
          exact hindep z hzW w hwW hzw
        exact mem_inter.mpr ⟨hwX, hwW⟩
      have hdeg_X : setDegree G z X ≤ m - 1 := by
        rw [setDegree_def]
        exact (Finset.card_le_card hsub_X).trans hXW
      have hdeg_Xc_H : setDegree G z Xᶜ = setDegree H z Xᶜ :=
        (setDegree_deleteEdges_of_notMem_matchingVertFinset G M hzW Xᶜ).symm
      have hdeg_Xc_H' : setDegree H z Xᶜ ≤ setDegree H' z Xᶜ + 1 :=
        setDegree_le_setDegree_deleteEdges_add_one H hP_disj z Xᶜ
      have hcut_H' : setDegree H' z Xᶜ ≤ cutDegree H' X :=
        setDegree_compl_le_cutDegree H' hzX
      have htot := setDegree_add_setDegree_compl G z X
      have hz_deg := hdeg z
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hXU
      obtain ⟨z, hzX⟩ := hXne
      have hX_sub_W : X ⊆ W := by
        intro w hwX
        by_contra hwW
        have hmem : w ∈ X ∩ U := mem_inter.mpr ⟨hwX, mem_compl.mpr hwW⟩
        rw [hXU] at hmem
        exact notMem_empty w hmem
      have hX_eq_XW : X ∩ W = X := inter_eq_left.mpr hX_sub_W
      have hX_card_le : #X ≤ m - 1 := hX_eq_XW ▸ hXW
      have hX_card_pos : 1 ≤ #X := Finset.card_pos.mpr ⟨z, hzX⟩
      have hsub_X : G.neighborFinset z ∩ X ⊆ X.erase z := by
        intro w hw
        obtain ⟨hwN, hwX⟩ := mem_inter.mp hw
        have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp hwN
        exact mem_erase.mpr ⟨hzw.ne', hwX⟩
      have hdeg_X : setDegree G z X ≤ #X - 1 := by
        rw [setDegree_def, ← Finset.card_erase_of_mem hzX]
        exact Finset.card_le_card hsub_X
      have hdeg_Xc_H : setDegree G z Xᶜ ≤ setDegree H z Xᶜ + 1 :=
        setDegree_le_setDegree_deleteEdges_add_one G hM_disj z Xᶜ
      have hdeg_Xc_H' : setDegree H z Xᶜ ≤ setDegree H' z Xᶜ + 1 :=
        setDegree_le_setDegree_deleteEdges_add_one H hP_disj z Xᶜ
      have hcut_H' : setDegree H' z Xᶜ ≤ cutDegree H' X :=
        setDegree_compl_le_cutDegree H' hzX
      have htot := setDegree_add_setDegree_compl G z X
      have hz_deg := hdeg z
      omega
  have hH'_conn : H'.IsEdgeConnected k := by
    rw [isEdgeConnected_iff_forall_cutDegree]
    intro X hXne hXc
    have hW_part : #(X ∩ W) + #(Xᶜ ∩ W) = #W := by
      rw [← Finset.card_union_of_disjoint
        (disjoint_compl_right.mono inter_subset_left inter_subset_left)]
      congr 1
      ext w
      simp only [mem_union, mem_inter, mem_compl]
      tauto
    by_cases hle : #(X ∩ W) ≤ #M
    · exact hcut_ge_of_inter_le X hXne (by omega)
    · rw [← cutDegree_compl H' X]
      exact hcut_ge_of_inter_le Xᶜ hXc (by omega)
  refine hH'_conn.mono ?_
  intro a b hab
  simp only [H', H, deleteEdges_adj, Finset.mem_coe, P, mem_insert, mem_singleton,
    mem_erase] at hab ⊢
  refine ⟨hab.1.1, ?_⟩
  rintro (h1 | h2 | ⟨_, h3⟩)
  · exact hab.2 (Or.inl h1)
  · exact hab.2 (Or.inr h2)
  · exact hab.1.2 h3

private lemma exists_larger_matching_isEdgeConnected_deleteEdges [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hcard : 2 * m ≤ Fintype.card V) (hdeg : ∀ v : V, k + m ≤ G.degree v)
    {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) (hs : #M < m)
    (hconn : (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k) :
    ∃ M' : Finset (Sym2 V), IsMatchingEdgeSet G M' ∧ #M' = #M + 1 ∧
      (G.deleteEdges (M' : Set (Sym2 V))).IsEdgeConnected k := by
  classical
  set H := G.deleteEdges (M : Set (Sym2 V))
  set W := matchingVertFinset M
  set U := Wᶜ
  have hW_card : #W = 2 * #M := card_matchingVertFinset hM
  by_cases hedge : ∃ u₀ ∈ U, ∃ v₀ ∈ U, G.Adj u₀ v₀
  · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hedge
    have hH_uv₀ : H.Adj u₀ v₀ :=
      deleteEdges_adj.mpr ⟨huv₀, notMem_of_notMem_matchingVertFinset (mem_compl.mp hu₀) v₀⟩
    have hH_deg : ∀ u ∈ U, k + (#Uᶜ + 2) / 2 ≤ H.degree u := by
      intro u hu
      rw [degree_deleteEdges_of_notMem_matchingVertFinset G M (mem_compl.mp hu), compl_compl]
      have hgu := hdeg u
      omega
    obtain ⟨x, hxU, y, hyU, hxyH, hH'_conn⟩ :=
      exists_removable_edge_in_induce hconn hu₀ hv₀ hH_uv₀ hH_deg
    have hxyG : G.Adj x y := (deleteEdges_adj.mp hxyH).1
    obtain ⟨hM', hcard'⟩ :=
      isMatchingEdgeSet_insert_of_notMem hM (mem_compl.mp hxU) (mem_compl.mp hyU) hxyG
    refine ⟨insert s(x, y) M, hM', hcard', ?_⟩
    have hEq_graph : G.deleteEdges ((insert s(x, y) M : Finset (Sym2 V)) : Set (Sym2 V)) =
        H.deleteEdges {s(x, y)} := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← deleteEdges_deleteEdges]
    rwa [hEq_graph]
  · push Not at hedge
    have hhindep : ∀ a ∉ W, ∀ b ∉ W, ¬ G.Adj a b :=
      fun a ha b hb ↦ hedge a (mem_compl.mpr ha) b (mem_compl.mpr hb)
    have hWU_card : #W + #U = Fintype.card V := card_add_card_compl W
    have hU_two : 1 < #U := by omega
    obtain ⟨u, v, huU, hvU, huv⟩ := Finset.one_lt_card_iff.mp hU_two
    have huW : u ∉ W := mem_compl.mp huU
    have hvW : v ∉ W := mem_compl.mp hvU
    have hsum : 2 * #M < G.degree u + G.degree v := by
      have hdu := hdeg u
      have hdv := hdeg v
      omega
    obtain ⟨x, y, hxyM, hux, hvy⟩ :=
      exists_edge_in_matching_adj_pair hM hhindep huW hvW hsum
    obtain ⟨hM', hcard'⟩ :=
      isMatchingEdgeSet_augment_pair hM hxyM huW hvW huv hux hvy
    exact ⟨insert s(u, x) (insert s(v, y) (M.erase s(x, y))), hM', hcard',
      isEdgeConnected_deleteEdges_augment_pair hdeg hM hs hhindep hxyM huW hvW huv⟩

/-- **Theorem 1.5(a)** ((a), Section 1, p. 3 and Section 4, p. 9):
let $G = (V, E)$ be a finite $k$-edge-connected simple graph and let $m$ be a non-negative integer
(in particular for every positive integer $m \ge 1$) such that $|V| \ge 2m$ and $d_G(v) \ge k + m$
for all $v \in V$. Then $G$ contains a matching $M$ with $|M| = m$ such that $G - M$ is
$k$-edge-connected. -/
theorem exists_matching_isEdgeConnected_deleteEdges
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hG : G.IsEdgeConnected k) (hcard : 2 * m ≤ Fintype.card V)
    (hdeg : ∀ v : V, k + m ≤ G.degree v) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = m ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k := by
  classical
  suffices ∀ s ≤ m, ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = s ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k from
    this m le_rfl
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨∅, isMatchingEdgeSet_empty G, card_empty, ?_⟩
    simpa using hG
  | succ s ih =>
    intro hsm
    obtain ⟨M, hM, hMs, hconn⟩ := ih (Nat.le_of_succ_le hsm)
    obtain ⟨M', hM', hM's, hconn'⟩ :=
      exists_larger_matching_isEdgeConnected_deleteEdges hcard hdeg hM (hMs ▸ hsm) hconn
    exact ⟨M', hM', hMs ▸ hM's, hconn'⟩

/-- **Theorem 1.5(a) (`minDegree` formulation)** ((a), Section 1, p. 3):
let $G = (V, E)$ be a finite $k$-edge-connected simple graph with $|V| \ge 2m$ and
$\delta(G) \ge k + m$. Then $G$ contains a matching $M$ with $|M| = m$ such that $G - M$ is
$k$-edge-connected. -/
theorem exists_matching_isEdgeConnected_deleteEdges_of_minDegree
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hG : G.IsEdgeConnected k) (hcard : 2 * m ≤ Fintype.card V)
    (hmin : k + m ≤ G.minDegree) :
    ∃ M : Finset (Sym2 V), IsMatchingEdgeSet G M ∧ #M = m ∧
      (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected k :=
  exists_matching_isEdgeConnected_deleteEdges hG hcard
    (fun v ↦ hmin.trans (G.minDegree_le_degree v))

/-! ### 4. Theorem 4.3: Vertices of Degree $k$ in Minimally $k$-(Edge-)Connected Graphs -/

private lemma two_mul_card_inter_degree_eq_ge
    [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : IsMinEdgeConnected G k)
    {D : Finset V} (hDk : cutDegree G D = k)
    {u₀ v₀ : V}
    (hu₀ : u₀ ∈ D ∩ (Finset.univ.filter fun v : V ↦ G.degree v = k)ᶜ)
    (hv₀ : v₀ ∈ Dᶜ ∩ (Finset.univ.filter fun v : V ↦ G.degree v = k)ᶜ)
    (huv₀ : G.Adj u₀ v₀) :
    k + 1 ≤ 2 * #(D ∩ Finset.univ.filter fun v : V ↦ G.degree v = k) := by
  obtain ⟨hG1, hG2⟩ := isMinEdgeConnected_iff.mp hG
  set S := Finset.univ.filter fun v : V ↦ G.degree v = k
  set U := Sᶜ
  have hno : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).IsEdgeConnected k :=
    fun x _ y _ hxy ↦ hG2 s(x, y) hxy
  obtain ⟨A, hAD, hAk, u, huAU, _, hiso⟩ :=
    exists_subset_isolated_of_cutDegree_eq hG1 hno hDk hu₀ hv₀ huv₀
  obtain ⟨huA, huU⟩ := mem_inter.mp huAU
  have hu_ge : k ≤ G.degree u := by
    have hle := hG1.le_degree (u := u)
    exact_mod_cast hle
  have hu_ne : G.degree u ≠ k := by
    intro hEq
    exact (mem_compl.mp huU) (mem_filter.mpr ⟨mem_univ u, hEq⟩)
  have hu_deg : k + 1 ≤ G.degree u := by omega
  have hAu_ne : (A.erase u).Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hA_eq : A = {u} := by
      rw [← Finset.insert_erase huA, hnot, insert_empty_eq]
    have hcut : cutDegree G A = G.degree u := by
      rw [hA_eq, cutDegree_singleton]
    omega
  have hAu_c : (A.erase u)ᶜ.Nonempty := ⟨u, mem_compl.mpr (notMem_erase u A)⟩
  have hAu_cut : k ≤ cutDegree G (A.erase u) :=
    isEdgeConnected_iff_forall_cutDegree.mp hG1 (A.erase u) hAu_ne hAu_c
  have hrel := cutDegree_add_setDegree_eq_cutDegree_erase_add_setDegree_compl G huA
  have htot := setDegree_add_setDegree_compl G u A
  have hsub : G.neighborFinset u ∩ A ⊆ D ∩ S := by
    intro w hw
    obtain ⟨hwN, hwA⟩ := mem_inter.mp hw
    have hwU : w ∉ U := fun hwU ↦
      hiso w (mem_inter.mpr ⟨hwA, hwU⟩) ((G.mem_neighborFinset u w).mp hwN)
    have hwS : w ∈ S := by simpa [U] using hwU
    exact mem_inter.mpr ⟨hAD hwA, hwS⟩
  have ha_le : setDegree G u A ≤ #(D ∩ S) := by
    rw [setDegree_def]
    exact Finset.card_le_card hsub
  omega

/-- **Theorem 4.3 (Edge-connected case)**
(, Section 4, p. 9; Mader 1971):
every finite nontrivial minimally $k$-edge-connected simple graph has at least $k + 1$ vertices of
degree $k$. -/
theorem card_degree_eq_ge_of_isMinEdgeConnected
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : IsMinEdgeConnected G k) :
    k + 1 ≤ #(Finset.univ.filter fun v : V ↦ G.degree v = k) := by
  classical
  obtain ⟨hG1, hG2⟩ := isMinEdgeConnected_iff.mp hG
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hfilter : (Finset.univ.filter fun v : V ↦ G.degree v = 0) = Finset.univ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, ← card_neighborFinset_eq_degree,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_neighborFinset]
      exact ⟨fun _ ↦ trivial, fun _ w hvw ↦ hG2 s(v, w) hvw IsEdgeConnected.zero⟩
    rw [hfilter, card_univ]
    exact Fintype.one_lt_card.le
  · set S := Finset.univ.filter fun v : V ↦ G.degree v = k
    set U := Sᶜ
    have hdeg_ge : ∀ v : V, k ≤ G.degree v := fun v ↦ by
      have hle := hG1.le_degree (u := v)
      exact_mod_cast hle
    have hU_deg : ∀ u ∈ U, k + 1 ≤ G.degree u := by
      intro u hu
      have hne : G.degree u ≠ k := fun hEq ↦ (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, hEq⟩)
      have hle := hdeg_ge u
      omega
    by_cases hedge : ∃ u₀ ∈ U, ∃ v₀ ∈ U, G.Adj u₀ v₀
    · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hedge
      obtain ⟨C, _, _, hCk, hv₀C, hu₀C⟩ :=
        exists_cut_of_not_isEdgeConnected_deleteEdges_singleton hG1 (hG2 s(u₀, v₀) huv₀)
      have h1 : k + 1 ≤ 2 * #(C ∩ S) :=
        two_mul_card_inter_degree_eq_ge hG hCk
          (mem_inter.mpr ⟨hv₀C, hv₀⟩) (mem_inter.mpr ⟨mem_compl.mpr hu₀C, hu₀⟩) huv₀.symm
      have h2 : k + 1 ≤ 2 * #(Cᶜ ∩ S) :=
        two_mul_card_inter_degree_eq_ge hG (by rw [cutDegree_compl, hCk])
          (mem_inter.mpr ⟨mem_compl.mpr hu₀C, hu₀⟩)
          (mem_inter.mpr ⟨by simpa using hv₀C, hv₀⟩) huv₀
      have hS_part : #(C ∩ S) + #(Cᶜ ∩ S) = #S := by
        rw [← Finset.card_union_of_disjoint
          (disjoint_compl_right.mono inter_subset_left inter_subset_left)]
        congr 1
        ext z
        simp only [mem_union, mem_inter, mem_compl]
        tauto
      omega
    · push Not at hedge
      by_cases hUne : U.Nonempty
      · obtain ⟨u, hu⟩ := hUne
        have hsub : G.neighborFinset u ⊆ S := by
          intro w hw
          by_contra hwS
          exact hedge u hu w (mem_compl.mpr hwS) ((G.mem_neighborFinset u w).mp hw)
        have hle : G.degree u ≤ #S := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_le_card hsub
        exact (hU_deg u hu).trans hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hUne
        have hS_univ : S = Finset.univ := by
          rw [← compl_compl S, show Sᶜ = ∅ from hUne, compl_empty]
        obtain ⟨v⟩ := (inferInstance : Nonempty V)
        have hlt := G.degree_lt_card_verts v
        have hle := hdeg_ge v
        rw [hS_univ, card_univ]
        omega

private lemma exists_degree_le_one_of_isAcyclic {α : Type*} [Fintype α] [Nonempty α]
    {H : SimpleGraph α} [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    ∃ x : α, H.degree x ≤ 1 := by
  by_contra hnot
  push Not at hnot
  have hsum_ge : 2 * Fintype.card α ≤ ∑ x : α, H.degree x := by
    calc 2 * Fintype.card α = ∑ _ : α, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ x : α, H.degree x := Finset.sum_le_sum fun x _ ↦ hnot x
  have hsum_eq : ∑ x : α, H.degree x = 2 * #H.edgeFinset :=
    H.sum_degrees_eq_twice_card_edges
  have hcard : H.edgeSet.ncard + 1 ≤ Nat.card α :=
    hH.ncard_edgeSet_add_one_le_card
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hcard
  omega

private lemma degree_induce_eq_setDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (x : (W : Set V)) :
    (G.induce (W : Set V)).degree x = setDegree G x.1 W := by
  rw [← card_neighborFinset_eq_degree, setDegree_def]
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
  · intro y hy
    have hadj : G.Adj x.1 y.1 := ((G.induce (W : Set V)).mem_neighborFinset x y).mp hy
    exact mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hadj, y.2⟩
  · intro y₁ _ y₂ _ hEq
    exact Subtype.ext hEq
  · intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    have hadj : G.Adj x.1 z := (G.mem_neighborFinset x.1 z).mp hz1
    exact ⟨⟨z, hz2⟩, ((G.induce (W : Set V)).mem_neighborFinset x ⟨z, hz2⟩).mpr hadj, rfl⟩

private lemma exists_setDegree_le_one_of_isAcyclic [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V}
    (hW : W.Nonempty) (hacyc : (G.induce (W : Set V)).IsAcyclic) :
    ∃ x ∈ W, setDegree G x W ≤ 1 := by
  have : Nonempty (W : Set V) := hW.to_subtype
  obtain ⟨⟨x, hx⟩, hdeg⟩ := exists_degree_le_one_of_isAcyclic hacyc
  rw [degree_induce_eq_setDegree] at hdeg
  exact ⟨x, hx, hdeg⟩

private lemma isAcyclic_induce_subset {G : SimpleGraph V} {W₁ W₂ : Finset V}
    (hsub : W₁ ⊆ W₂) (hacyc : (G.induce (W₂ : Set V)).IsAcyclic) :
    (G.induce (W₁ : Set V)).IsAcyclic := by
  let f : G.induce (W₁ : Set V) ↪g G.induce (W₂ : Set V) :=
    { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
      inj' := fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl }
  exact hacyc.embedding f

private lemma setDegree_eq_zero_or_exists_ne_setDegree_le_one_of_isAcyclic
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} (hacyc : (G.induce (W : Set V)).IsAcyclic) {y : V} (hy : y ∈ W) :
    setDegree G y W = 0 ∨ ∃ w ∈ W, w ≠ y ∧ setDegree G w W ≤ 1 := by
  suffices ∀ n : ℕ, ∀ W : Finset V, #W = n → (G.induce (W : Set V)).IsAcyclic →
      ∀ y ∈ W, setDegree G y W = 0 ∨ ∃ w ∈ W, w ≠ y ∧ setDegree G w W ≤ 1 from
    this #W W rfl hacyc y hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hcard hacyc y hy
    obtain ⟨x, hxW, hxdeg⟩ := exists_setDegree_le_one_of_isAcyclic ⟨y, hy⟩ hacyc
    by_cases hxy : x ≠ y
    · exact Or.inr ⟨x, hxW, hxy, hxdeg⟩
    · push Not at hxy
      subst hxy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxdeg with h0 | h1
      · exact Or.inl h0
      · rw [setDegree_def, Finset.card_eq_one] at h1
        obtain ⟨z, hz_eq⟩ := h1
        have hz_mem : z ∈ G.neighborFinset x ∩ W := hz_eq ▸ mem_singleton_self z
        obtain ⟨hzN, hzW⟩ := mem_inter.mp hz_mem
        have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hzN
        have hzx_ne : z ≠ x := hxz.ne'
        set W' := W.erase x
        have hzW' : z ∈ W' := mem_erase.mpr ⟨hzx_ne, hzW⟩
        have hlt : #W' < n := hcard ▸ Finset.card_erase_lt_of_mem hy
        have hacyc' : (G.induce (W' : Set V)).IsAcyclic :=
          isAcyclic_induce_subset (erase_subset x W) hacyc
        have hW_split : ∀ v : V, setDegree G v W = setDegree G v {x} + setDegree G v W' := by
          intro v
          have hdisj : Disjoint ({x} : Finset V) W' :=
            Finset.disjoint_singleton_left.mpr (notMem_erase x W)
          have hEq : {x} ∪ W' = W := by
            rw [singleton_union, insert_erase hy]
          rw [← setDegree_add_setDegree_disjoint G v hdisj, hEq]
        rcases ih #W' hlt W' rfl hacyc' z hzW' with hz0 | ⟨w, hwW', hwz, hwdeg⟩
        · refine Or.inr ⟨z, hzW, hzx_ne, ?_⟩
          have hle1 : setDegree G z {x} ≤ 1 :=
            (setDegree_le_card G z {x}).trans (by simp)
          have hsplit := hW_split z
          omega
        · refine Or.inr ⟨w, erase_subset x W hwW', (mem_erase.mp hwW').1, ?_⟩
          have hw_not_adj : ¬ G.Adj w x := by
            intro hwx
            have hmem : w ∈ G.neighborFinset x ∩ W :=
              mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hwx.symm, erase_subset x W hwW'⟩
            rw [hz_eq, mem_singleton] at hmem
            exact hwz hmem
          have hw_zero : setDegree G w {x} = 0 :=
            (setDegree_eq_zero_iff G w {x}).mpr fun u hu ↦ by
              rw [mem_singleton.mp hu]
              exact hw_not_adj
          have hsplit := hW_split w
          omega

private lemma isAcyclic_induce_of_isMinVertexConnected
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hG : IsMinVertexConnected G k)
    {W : Finset V} (hW : ∀ w ∈ W, G.degree w ≠ k) :
    (G.induce (W : Set V)).IsAcyclic := by
  obtain ⟨hG1, hG2⟩ := isMinVertexConnected_iff.mp hG
  intro u c hc
  let emb : G.induce (W : Set V) ↪g G := Embedding.induce (W : Set V)
  have hc' : (c.map emb.toHom).IsCycle := hc.map emb.injective
  have hce : ∀ e ∈ (c.map emb.toHom).edges, G.IsEssentialEdge k e := by
    intro e he
    have heG : e ∈ G.edgeSet := (c.map emb.toHom).edges_subset_edgeSet he
    exact ⟨heG, hG2 e heG⟩
  obtain ⟨v, hv_supp, hv_deg⟩ :=
    G.exists_degree_eq_of_isCycle_of_isEssentialEdge hk hG1 hc' hce
  rw [Walk.support_map] at hv_supp
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv_supp
  exact hW w.1 w.2 hv_deg

private lemma exists_isSemifragment_of_isMinVertexConnected_adj
    {G : SimpleGraph V} {k : ℕ} (hG : IsMinVertexConnected G k)
    {x y : V} (hxy : G.Adj x y) :
    ∃ T F : Set V, (G.deleteEdges {s(x, y)}).IsSemifragment T F ∧
      T.encard < (k : ℕ∞) ∧ x ∈ F ∧ y ∈ (T ∪ F)ᶜ := by
  obtain ⟨hG1, hG2⟩ := isMinVertexConnected_iff.mp hG
  have hnot : ¬ (G.deleteEdges {s(x, y)}).IsVertexConnected k := hG2 s(x, y) hxy
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT, hnp⟩ := hnot hG1.add_one_le_card
  obtain ⟨F₀, hF₀⟩ := exists_isSemifragment_of_not_preconnected hnp
  have hsep : (x ∈ F₀ ∧ y ∈ (T ∪ F₀)ᶜ) ∨ (y ∈ F₀ ∧ x ∈ (T ∪ F₀)ᶜ) := by
    by_contra hno
    have hext : G.externalNeighborSet F₀ ⊆ T := by
      rintro v ⟨hvF, u, huF, hadj⟩
      by_cases he : s(u, v) = s(x, y)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hvB : v ∉ (T ∪ F₀)ᶜ := fun hvB ↦ hno (Or.inl ⟨huF, hvB⟩)
          rw [Set.notMem_compl_iff] at hvB
          exact hvB.resolve_right hvF
        · have hvB : v ∉ (T ∪ F₀)ᶜ := fun hvB ↦ hno (Or.inr ⟨huF, hvB⟩)
          rw [Set.notMem_compl_iff] at hvB
          exact hvB.resolve_right hvF
      · exact hF₀.2.2.2 ⟨hvF, u, huF, deleteEdges_adj.mpr ⟨hadj, he⟩⟩
    have hsemi : G.IsSemifragment T F₀ := ⟨hF₀.1, hF₀.2.1, hF₀.2.2.1, hext⟩
    exact hT.not_ge (hsemi.le_encard_of_isVertexConnected hG1)
  rcases hsep with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact ⟨T, F₀, hF₀, hT, hx, hy⟩
  · refine ⟨T, (T ∪ F₀)ᶜ, hF₀.compl, hT, hx, ?_⟩
    intro hmem
    rcases hmem with hyT | hyB
    · exact Set.disjoint_left.mp hF₀.1 hy hyT
    · exact hyB (Or.inr hy)

/-- **Theorem 4.3 (Vertex-connected case)**
(, Section 4, p. 9; Mader 1972):
every finite minimally $k$-connected simple graph ($k \ge 1$) has at least $k + 1$ vertices of
degree $k$. -/
theorem card_degree_eq_ge_of_isMinVertexConnected
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hG : IsMinVertexConnected G k) :
    k + 1 ≤ #(Finset.univ.filter fun v : V ↦ G.degree v = k) := by
  classical
  obtain ⟨hG1, _⟩ := isMinVertexConnected_iff.mp hG
  set S := Finset.univ.filter fun v : V ↦ G.degree v = k
  set U := Sᶜ
  have hdeg_ge : ∀ v : V, k ≤ G.degree v := by
    intro v
    have hle := hG1.le_encard_neighborSet v
    rw [← G.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard,
      G.card_neighborFinset_eq_degree] at hle
    exact_mod_cast hle
  have hU_deg : ∀ u ∈ U, k + 1 ≤ G.degree u := by
    intro u hu
    have hne : G.degree u ≠ k := fun hEq ↦ (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, hEq⟩)
    have hle := hdeg_ge u
    omega
  have hV_card : k + 1 ≤ Fintype.card V := by
    have hle := hG1.add_one_le_card
    rw [ENat.card_eq_coe_fintype_card] at hle
    exact_mod_cast hle
  by_contra hlt_S
  have hS_le : #S ≤ k := by omega
  have hSU_card : #S + #U = Fintype.card V := by
    rw [card_add_card_compl]
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hU_acyc : (G.induce (U : Set V)).IsAcyclic :=
    isAcyclic_induce_of_isMinVertexConnected hk hG
      (fun u hu hEq ↦ (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, hEq⟩))
  obtain ⟨x, hxU, hxU_deg⟩ := exists_setDegree_le_one_of_isAcyclic hUne hU_acyc
  have hx_tot : setDegree G x U + setDegree G x S = G.degree x := by
    have h := setDegree_add_setDegree_compl G x S
    rwa [add_comm] at h
  have hxS_le : setDegree G x S ≤ #S := setDegree_le_card G x S
  have hx_deg := hU_deg x hxU
  have hxU_eq : setDegree G x U = 1 := by omega
  have hxS_eq : setDegree G x S = #S := by omega
  have hS_sub_N : S ⊆ G.neighborFinset x := by
    have hEq : G.neighborFinset x ∩ S = S :=
      Finset.eq_of_subset_of_card_le inter_subset_right (by rw [← setDegree_def, hxS_eq])
    rw [← hEq]
    exact inter_subset_left
  have hNU_ne : (G.neighborFinset x ∩ U).Nonempty := by
    rw [← Finset.card_pos, ← setDegree_def, hxU_eq]
    exact Nat.zero_lt_one
  obtain ⟨y, hyNU⟩ := hNU_ne
  obtain ⟨hyN, hyU⟩ := mem_inter.mp hyNU
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
  obtain ⟨T, F, hTF, hT_lt, hxF, hyB_set⟩ :=
    exists_isSemifragment_of_isMinVertexConnected_adj hG hxy
  set T_fin := T.toFinset
  set B := (T ∪ F)ᶜ.toFinset
  have hT_card : #T_fin ≤ k - 1 := by
    rw [← Set.coe_toFinset T, Set.encard_coe_eq_coe_finsetCard] at hT_lt
    have hlt_nat : #T_fin < k := by exact_mod_cast hT_lt
    omega
  have hyB : y ∈ B := Set.mem_toFinset.mpr hyB_set
  have hBU : B ⊆ U := by
    intro v hvB
    by_contra hvU
    have hvS : v ∈ S := by simpa [U] using hvU
    have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp (hS_sub_N hvS)
    have hvy : v ≠ y := fun hEq ↦ hvU (hEq ▸ hyU)
    have hne_edge : s(x, v) ≠ s(x, y) := by
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hvy rfl
      · exact G.loopless.irrefl v hxv
    have hvT : v ∈ T :=
      hTF.2.2.2 ⟨fun hvF ↦ (Set.mem_toFinset.mp hvB) (Or.inr hvF),
        x, hxF, deleteEdges_adj.mpr ⟨hxv, hne_edge⟩⟩
    exact (Set.mem_toFinset.mp hvB) (Or.inl hvT)
  have hB_acyc : (G.induce (B : Set V)).IsAcyclic :=
    isAcyclic_induce_subset hBU hU_acyc
  have hBc_sub : ∀ w ∈ B, ∀ z ∈ G.neighborFinset w ∩ Bᶜ,
      s(w, z) = s(x, y) ∨ z ∈ T_fin := by
    intro w hwB z hz
    obtain ⟨hzN, hzBc⟩ := mem_inter.mp hz
    have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hzN
    by_cases he : s(w, z) = s(x, y)
    · exact Or.inl he
    · refine Or.inr (Set.mem_toFinset.mpr ?_)
      have hzTF : z ∈ T ∪ F := by
        by_contra hznot
        exact (mem_compl.mp hzBc) (Set.mem_toFinset.mpr hznot)
      rcases hzTF with hzT | hzF
      · exact hzT
      · exfalso
        have hne_zw : s(z, w) ∉ ({s(x, y)} : Set (Sym2 V)) := by
          rw [Set.mem_singleton_iff, Sym2.eq_swap]
          exact he
        have hwT : w ∈ T :=
          hTF.2.2.2 ⟨fun hwF ↦ (Set.mem_toFinset.mp hwB) (Or.inr hwF),
            z, hzF, deleteEdges_adj.mpr ⟨hwz.symm, hne_zw⟩⟩
        exact (Set.mem_toFinset.mp hwB) (Or.inl hwT)
  rcases setDegree_eq_zero_or_exists_ne_setDegree_le_one_of_isAcyclic hB_acyc hyB with
    hy0 | ⟨w, hwB, hwy, hw1⟩
  · have hyBc_sub : G.neighborFinset y ∩ Bᶜ ⊆ insert x T_fin := by
      intro z hz
      rcases hBc_sub y hyB z hz with he | hzT
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hxy.ne'
        · exact h2 ▸ mem_insert_self x T_fin
      · exact mem_insert_of_mem hzT
    have hyBc_le : setDegree G y Bᶜ ≤ k := by
      rw [setDegree_def]
      calc #(G.neighborFinset y ∩ Bᶜ) ≤ #(insert x T_fin) := Finset.card_le_card hyBc_sub
        _ ≤ #T_fin + 1 := Finset.card_insert_le x T_fin
        _ ≤ k := by omega
    have htot := setDegree_add_setDegree_compl G y B
    have hy_deg := hU_deg y hyU
    omega
  · have hwBc_sub : G.neighborFinset w ∩ Bᶜ ⊆ T_fin := by
      intro z hz
      rcases hBc_sub w hwB z hz with he | hzT
      · exfalso
        rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (Set.mem_toFinset.mp hwB) (Or.inr hxF)
        · exact hwy rfl
      · exact hzT
    have hwBc_le : setDegree G w Bᶜ ≤ k - 1 := by
      rw [setDegree_def]
      exact (Finset.card_le_card hwBc_sub).trans hT_card
    have htot := setDegree_add_setDegree_compl G w B
    have hw_deg := hU_deg w (hBU hwB)
    omega

end Papers.arxiv_2608_03643
