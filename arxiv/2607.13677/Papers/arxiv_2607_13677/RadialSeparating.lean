module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Radial-Graph Vertex-Connectivity Characterization (Sections 4.1–4.2)

This module formalizes Sections 4.1–4.2 of Yi-Jun Chang, Yi-Xuan Lee, and Meng-Tsung Tsai,
*"Local Certification of Vertex and Edge Connectivity"* (`arXiv:2607.13677`):

1. **Even-degree cycle decomposition** (`even_degree_cycle_decomp`) and **$G$-separating cycles**
   (`IsGSeparatingCycle`), proving **Lemma 4 (`lem:separating`, `main.tex:312-318`)**:
   minimum vertex cuts correspond to $G$-separating cycles in `Λ(G)`.
2. **Excluding $G$-facial cycles (`lem:nonsep`, `main.tex:376-422`)**: in a `3`-vertex-connected
   planar map, no $G$-facial cycle is $G$-separating (via Menger's theorem and a `K_{3,3}`-minor
   in `R(G)`).
3. **3-connected face-boundary lemmas** (`edgeIncidentFace_of_adj_of_threeConnected`,
   `shared_edge_of_two_vertices_two_faces`) and the **2-connected to 3-connected 4-cycle
   characterization** (`isVertexConnected_three_iff_no_bad_fourCycle`).
4. **Cycles $\leftrightarrow$ cuts (`lem:cycle-to-cut`, `lem:make-chordless`, `main.tex:446-527`)**
   and **Lemma 6 (`thm:kappa-radial`, `main.tex:429-436`)**: for any `3`-vertex-connected planar
   map `M` on `≥ 5` vertices, `G.vertexConnectivity` equals half the minimum length of a
   `G`-chordless, non-`G`-facial cycle in `Λ(G)`. Also includes the general formula with
   `min (ENat.card V - 1) ...` and the explicit `K_4` counterexample
   (`counterexample_kappa_radial_K4`) to the unguarded `|V| = 4` case.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Cycle Edges and Even-Degree Cycle Decomposition -/

section CycleDecomp

variable {W : Type*}

/-- The set of undirected edges traversed by a cyclic list `C : List W`. -/
@[expose]
def cycleEdges (C : List W) : Set (Sym2 W) :=
  {e | ∃ (i : ℕ) (hi : i < C.length),
    e = s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))}

/-- Membership in `cycleEdges C`. -/
theorem mem_cycleEdges {C : List W} {e : Sym2 W} :
    e ∈ cycleEdges C ↔ ∃ (i : ℕ) (hi : i < C.length),
      e = s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
  Iff.rfl

/-- Every simple cycle in `H` has all its edges in `H.edgeSet`. -/
theorem cycleEdges_subset_edgeSet {H : SimpleGraph W} {C : List W}
    (hC : IsSimpleCycleList H C) : cycleEdges C ⊆ H.edgeSet := by
  rw [isSimpleCycleList_iff] at hC
  rintro e ⟨i, hi, rfl⟩
  exact hC.2.2 i hi

/-- A simple cycle `C` in `H` has at least one edge. -/
theorem cycleEdges_nonempty {H : SimpleGraph W} {C : List W}
    (hC : IsSimpleCycleList H C) : (cycleEdges C).Nonempty := by
  rw [isSimpleCycleList_iff] at hC
  have h0 : 0 < C.length := by omega
  exact ⟨s(C[0]'h0, C[1 % C.length]'(Nat.mod_lt _ h0)), 0, h0, rfl⟩

/-- At every vertex `w`, the number of edges of a simple cycle `C` incident to `w` is `2` if
`w ∈ C` and `0` if `w ∉ C`. -/
private lemma card_cycleEdges_incident [DecidableEq W]
    {H : SimpleGraph W} {C : List W} (hC : IsSimpleCycleList H C) (w : W) :
    ({u : W | s(w, u) ∈ cycleEdges C}).ncard = if w ∈ C then 2 else 0 := by
  classical
  rw [isSimpleCycleList_iff] at hC
  have hlen3 : 3 ≤ C.length := hC.1
  have hpos : 0 < C.length := by omega
  by_cases hw : w ∈ C
  · simp only [hw, ↓reduceIte]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    let jPrev : ℕ := (j + C.length - 1) % C.length
    let jNext : ℕ := (j + 1) % C.length
    have hjP_lt : jPrev < C.length := Nat.mod_lt _ hpos
    have hjN_lt : jNext < C.length := Nat.mod_lt _ hpos
    have hjP_succ : (jPrev + 1) % C.length = j := by
      dsimp only [jPrev]
      rw [Nat.add_mod ((j + C.length - 1) % C.length) 1, Nat.mod_mod, ← Nat.add_mod]
      rw [show j + C.length - 1 + 1 = j + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    have hne : C[jPrev]'hjP_lt ≠ C[jNext]'hjN_lt := by
      intro heq
      have hidx : jPrev = jNext := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
      have hmod : (jPrev + 1) % C.length = (jNext + 1) % C.length :=
        congrArg (fun t ↦ (t + 1) % C.length) hidx
      rw [hjP_succ] at hmod
      have h2 : (jNext + 1) % C.length = (j + 2) % C.length := by
        dsimp only [jNext]
        rw [Nat.add_mod ((j + 1) % C.length) 1, Nat.mod_mod, ← Nat.add_mod]
      rw [h2] at hmod
      by_cases hlt2 : j + 2 < C.length
      · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
      · have hsub : (j + 2) % C.length = j + 2 - C.length := by
          have h1 : (j + 2) % C.length = (j + 2 - C.length + C.length) % C.length :=
            congrArg (· % C.length) (by omega)
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod; omega
    have hset : ({u : W | s(C[j]'hj, u) ∈ cycleEdges C} : Set W) =
        {C[jPrev]'hjP_lt, C[jNext]'hjN_lt} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, hedge⟩
        rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hij : i = j := ((List.Nodup.getElem_inj_iff hC.2.1).mp h1).symm
          subst hij; right; exact h2
        · have hsucc : (i + 1) % C.length = j := ((List.Nodup.getElem_inj_iff hC.2.1).mp h1).symm
          have hij : i = jPrev := by
            dsimp only [jPrev]
            rw [← hsucc]
            by_cases hi1 : i + 1 < C.length
            · rw [Nat.mod_eq_of_lt hi1, show i + 1 + C.length - 1 = i + C.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hi_eq : i = C.length - 1 := by omega
              subst hi_eq
              rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self, zero_add,
                Nat.mod_eq_of_lt (by omega)]
          subst hij; left; exact h2
      · rintro (rfl | rfl)
        · refine ⟨jPrev, hjP_lt, ?_⟩
          simp only [hjP_succ]; exact Sym2.eq_swap
        · exact ⟨j, hj, rfl⟩
    rw [hset, Set.ncard_pair hne]
  · simp only [hw, ↓reduceIte]
    have hemp : ({u : W | s(w, u) ∈ cycleEdges C} : Set W) = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hi, hedge⟩
      rcases Sym2.eq_iff.mp hedge with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hw (List.getElem_mem hi)
      · exact hw (List.getElem_mem _)
    rw [hemp, Set.ncard_empty]

/-- In a finite simple graph with all degrees even and at least one edge, there exists a simple
cycle (extracted from a maximum-length simple path). -/
private lemma exists_simpleCycle_of_even_degree [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (heven : ∀ w : W, Even (H.degree w))
    {u₀ v₀ : W} (h0 : H.Adj u₀ v₀) : ∃ C : List W, IsSimpleCycleList H C := by
  classical
  have hbase : IsSimplePathList H [u₀, v₀] :=
    isSimplePathList_iff.mpr ⟨by simp, by simp [h0.ne], by simp [h0]⟩
  have hle_card : ∀ n : ℕ, (∃ P : List W, IsSimplePathList H P ∧ P.length = n) →
      n ≤ Fintype.card W := by
    rintro n ⟨P, hP, rfl⟩
    have hnd : P.Nodup := (isSimplePathList_iff.mp hP).2.1
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ P.toFinset
  let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter
    fun n ↦ ∃ P : List W, IsSimplePathList H P ∧ P.length = n
  have hS_ne : S.Nonempty := by
    refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [u₀, v₀], hbase, rfl⟩⟩
    have h2le : 2 ≤ Fintype.card W := hle_card 2 ⟨[u₀, v₀], hbase, rfl⟩
    omega
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp hm_mem).2
  have h2le_m : 2 ≤ m := Finset.le_max' S 2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hle_card 2 ⟨[u₀, v₀], hbase, rfl⟩; omega), [u₀, v₀], hbase, rfl⟩)
  rw [isSimplePathList_iff] at hP
  have hm_pos : 0 < P.length := by omega
  let xLast := P[P.length - 1]'(by omega)
  let xPrev := P[P.length - 2]'(by omega)
  have hadj_prev : H.Adj xPrev xLast := by
    have hch := List.isChain_iff_getElem.mp hP.2.2 (P.length - 2) (by omega)
    simpa only [show P.length - 2 + 1 = P.length - 1 by omega] using hch
  have hdeg_pos : 0 < H.degree xLast := by
    rw [SimpleGraph.degree, Finset.card_pos]
    exact ⟨xPrev, (mem_neighborFinset H xLast xPrev).mpr hadj_prev.symm⟩
  have hdeg_ge2 : 2 ≤ H.degree xLast := by
    rcases heven xLast with ⟨r, hr⟩; omega
  have hne_prev : ((H.neighborFinset xLast).erase xPrev).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_neighborFinset H xLast xPrev).mpr
      hadj_prev.symm)]
    change 0 < H.degree xLast - 1; omega
  obtain ⟨y, hy_mem⟩ := hne_prev
  have hy_ne_prev : y ≠ xPrev := (Finset.mem_erase.mp hy_mem).1
  have hy_adj : H.Adj xLast y := (mem_neighborFinset H xLast y).mp (Finset.mem_erase.mp hy_mem).2
  have hy_in_P : y ∈ P := by
    by_contra hnot
    have hP' : IsSimplePathList H (P ++ [y]) := by
      rw [isSimplePathList_iff]
      refine ⟨by simp, List.nodup_append.mpr ⟨hP.2.1, List.nodup_singleton y, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hnot (h ▸ ha)⟩, ?_⟩
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hi' : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
        exact List.isChain_iff_getElem.mp hP.2.2 i hi'
      · have hi_eq : i = P.length - 1 := by omega
        subst hi_eq
        rw [List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
        simpa [xLast] using hy_adj
    have hlen' : (P ++ [y]).length = m + 1 := by simp [hPlen]
    have hm1_le : m + 1 ≤ Fintype.card W := hle_card (m + 1) ⟨P ++ [y], hP', hlen'⟩
    have hm1_mem : m + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), P ++ [y], hP', hlen'⟩
    have := Finset.le_max' S (m + 1) hm1_mem
    omega
  obtain ⟨j, hj, hy_eq⟩ := List.getElem_of_mem hy_in_P
  have hj_ne_last : j ≠ P.length - 1 := fun h ↦ hy_adj.ne (by
    change P[P.length - 1]'(by omega) = y; rw [← hy_eq]; congr 1; exact h.symm)
  have hj_ne_prev : j ≠ P.length - 2 := fun h ↦ hy_ne_prev (by
    change y = P[P.length - 2]'(by omega); rw [← hy_eq]; congr 1)
  have hj_lt : j + 2 < P.length := by omega
  refine ⟨P.drop j, ?_⟩
  rw [isSimpleCycleList_iff]
  refine ⟨by simp; omega, hP.2.1.drop, fun i hi ↦ ?_⟩
  have hi' : i < P.length - j := by simpa [List.length_drop] using hi
  by_cases hi1 : i + 1 < P.length - j
  · have hmod : (i + 1) % (P.drop j).length = i + 1 := by
      rw [List.length_drop]; exact Nat.mod_eq_of_lt hi1
    simp only [hmod, List.getElem_drop]
    have hch := List.isChain_iff_getElem.mp hP.2.2 (j + i) (by omega)
    simpa [Nat.add_assoc] using hch
  · have hmod : (i + 1) % (P.drop j).length = 0 := by
      rw [List.length_drop, show i + 1 = P.length - j by omega, Nat.mod_self]
    simp only [hmod, List.getElem_drop, Nat.add_zero]
    have hji : P[j + i]'(by omega) = xLast := by
      change P[j + i]'(by omega) = P[P.length - 1]'(by omega); congr 1; omega
    rw [hji, hy_eq]
    exact hy_adj

/-- Every finite simple graph whose vertices all have even degree decomposes into pairwise
edge-disjoint simple cycles. -/
theorem even_degree_cycle_decomp [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (heven : ∀ w : W, Even (H.degree w)) :
    ∃ Cs : List (List W),
      (∀ C ∈ Cs, IsSimpleCycleList H C) ∧
      Cs.Pairwise (fun C₁ C₂ ↦ Disjoint (cycleEdges C₁) (cycleEdges C₂)) ∧
      (∀ e : Sym2 W, e ∈ H.edgeSet ↔ ∃ C ∈ Cs, e ∈ cycleEdges C) := by
  classical
  -- Strong induction on `H.edgeFinset.card`.
  suffices hmain : ∀ (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj],
      H.edgeFinset.card ≤ n → (∀ w : W, Even (H.degree w)) →
      ∃ Cs : List (List W),
        (∀ C ∈ Cs, IsSimpleCycleList H C) ∧
        Cs.Pairwise (fun C₁ C₂ ↦ Disjoint (cycleEdges C₁) (cycleEdges C₂)) ∧
        (∀ e : Sym2 W, e ∈ H.edgeSet ↔ ∃ C ∈ Cs, e ∈ cycleEdges C) from
    hmain H.edgeFinset.card H le_rfl heven
  intro n
  induction n with
  | zero =>
    intro H _ hcard _
    refine ⟨[], by simp, .nil, fun e ↦ ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    intro he
    have : e ∈ H.edgeFinset := mem_edgeFinset.mpr he
    have := Finset.card_pos.mpr ⟨e, this⟩
    omega
  | succ n ih =>
    intro H _ hcard hev
    by_cases hemp : H.edgeFinset = ∅
    · refine ⟨[], by simp, .nil, fun e ↦ ?_⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      intro he
      have : e ∈ H.edgeFinset := mem_edgeFinset.mpr he
      rw [hemp] at this; exact Finset.notMem_empty e this
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have he₀' : e₀ ∈ H.edgeSet := mem_edgeFinset.mp he₀
      induction e₀ using Sym2.ind with | _ u₀ v₀ =>
      obtain ⟨C, hC⟩ := exists_simpleCycle_of_even_degree H hev he₀'
      let H' : SimpleGraph W := H.deleteEdges (cycleEdges C)
      have hH'_le : H' ≤ H := deleteEdges_le (cycleEdges C)
      have hsub : cycleEdges C ⊆ H.edgeSet := cycleEdges_subset_edgeSet hC
      have hcard_lt : H'.edgeFinset.card < H.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (fun e he ↦ mem_edgeFinset.mpr
          (edgeSet_mono hH'_le (mem_edgeFinset.mp he)))]
        obtain ⟨ec, hec⟩ := cycleEdges_nonempty hC
        exact ⟨ec, mem_edgeFinset.mpr (hsub hec), fun hmem ↦ by
          have hm : ec ∈ H'.edgeSet := mem_edgeFinset.mp hmem
          rw [edgeSet_deleteEdges] at hm
          exact hm.2 hec⟩
      have hev' : ∀ w : W, Even (H'.degree w) := by
        intro w
        let Nc : Finset W := Finset.univ.filter fun u : W ↦ s(w, u) ∈ cycleEdges C
        have hdisj : Disjoint (H'.neighborFinset w) Nc := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have hadj := (mem_neighborFinset H' w u).mp hu1
          rw [deleteEdges_adj] at hadj
          exact hadj.2 (Finset.mem_filter.mp hu2).2
        have hunion : H'.neighborFinset w ∪ Nc = H.neighborFinset w := by
          ext u
          simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
            true_and, Nc, H', deleteEdges_adj]
          constructor
          · rintro (⟨h, _⟩ | h)
            · exact h
            · exact hsub h
          · intro h
            by_cases hc : s(w, u) ∈ cycleEdges C
            · exact Or.inr hc
            · exact Or.inl ⟨h, hc⟩
        have hadd : H'.degree w + Nc.card = H.degree w := by
          change (H'.neighborFinset w).card + Nc.card = (H.neighborFinset w).card
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hNc_set : (Nc : Set W) = {u : W | s(w, u) ∈ cycleEdges C} := by
          ext u; simp [Nc]
        have hNc : Nc.card = if w ∈ C then 2 else 0 := by
          rw [← Set.ncard_coe_finset, hNc_set]; exact card_cycleEdges_incident hC w
        rcases hev w with ⟨r, hr⟩
        split_ifs at hNc with hw
        · refine ⟨r - 1, ?_⟩; omega
        · refine ⟨r, ?_⟩; omega
      obtain ⟨Cs, hCs_cyc, hCs_disj, hCs_cov⟩ := ih H' (by omega) hev'
      refine ⟨C :: Cs, ?_, ?_, ?_⟩
      · intro C' hC'
        rcases List.mem_cons.mp hC' with rfl | hmem
        · exact hC
        · have hc' := hCs_cyc C' hmem
          rw [isSimpleCycleList_iff] at hc' ⊢
          exact ⟨hc'.1, hc'.2.1, fun i hi ↦ hH'_le (hc'.2.2 i hi)⟩
      · refine List.pairwise_cons.mpr ⟨fun C' hC' ↦ ?_, hCs_disj⟩
        rw [Set.disjoint_left]
        intro e he1 he2
        have heH' : e ∈ H'.edgeSet := (hCs_cov e).mpr ⟨C', hC', he2⟩
        rw [edgeSet_deleteEdges] at heH'
        exact heH'.2 he1
      · intro e
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · intro he
          by_cases hc : e ∈ cycleEdges C
          · exact Or.inl hc
          · refine Or.inr ((hCs_cov e).mp ?_)
            rw [edgeSet_deleteEdges]; exact ⟨he, hc⟩
        · rintro (hc | hrest)
          · exact hsub hc
          · exact edgeSet_mono hH'_le ((hCs_cov e).mpr hrest)

end CycleDecomp

/-! ### 2. $G$-Separating Cycles and Lemma 4 (`lem:separating`) -/

section SeparatingCycles

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- A simple cycle `C` in `Λ(G)` is **`G`-separating** (`main.tex:307-309`) if in `augRadialMap M`
both sides of its `JordanPartition` contain vertices of `G`. -/
def IsGSeparatingCycle (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    (C : List (V ⊕ Face M)) : Prop :=
  IsSimpleCycleList (radialGraph M) C ∧
    ∃ J : JordanPartition (augRadialMap h2 M) C,
      (∃ u : V, ∃ hu : (.inl u : V ⊕ Face M) ∉ C, J.vertSide (.inl u) hu = false) ∧
      (∃ v : V, ∃ hv : (.inl v : V ⊕ Face M) ∉ C, J.vertSide (.inl v) hv = true)

/-- Semantic characterization of `IsGSeparatingCycle`. -/
theorem isGSeparatingCycle_iff (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    {C : List (V ⊕ Face M)} :
    IsGSeparatingCycle h2 M C ↔
      IsSimpleCycleList (radialGraph M) C ∧
        ∃ J : JordanPartition (augRadialMap h2 M) C,
          (∃ u : V, ∃ hu : (.inl u : V ⊕ Face M) ∉ C, J.vertSide (.inl u) hu = false) ∧
          (∃ v : V, ∃ hv : (.inl v : V ⊕ Face M) ∉ C, J.vertSide (.inl v) hv = true) :=
  Iff.rfl

/-- Converse of Lemma 4 (`lem:separating`): if `C` is a `G`-separating cycle in `Λ(G)`, then
`radialVerts C` is a vertex cut of `G`. -/
theorem IsGSeparatingCycle.isVertexCut {h2 : G.IsVertexConnected 2} {M : PlanarMap G}
    {C : List (V ⊕ Face M)} (hsep : IsGSeparatingCycle h2 M C) :
    IsVertexCut G (radialVerts C) := by
  rw [isGSeparatingCycle_iff] at hsep
  rcases hsep with ⟨_, J, ⟨u, hu, huF⟩, ⟨v, hv, hvT⟩⟩
  rw [isVertexCut_iff]
  intro hpre
  obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨v, hv⟩
  have hreach : ((augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C}ᶜ)).Reachable
      ⟨.inl u, hu⟩ ⟨.inl v, hv⟩ :=
    ⟨p.map (⟨fun x ↦ ⟨.inl x.1, x.2⟩, fun hab ↦ hab⟩ :
      G.induce (radialVerts C)ᶜ →g (augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C}ᶜ))⟩
  exact J.not_reachable_of_ne_side hu hv (by rw [huF, hvT]; decide) hreach

/-- Forward direction of Lemma 4 (`lem:separating`, `main.tex:312-318`): for every minimum vertex
cut `S` of a finite `2`-vertex-connected planar map `M`, there exists a `G`-separating cycle `C`
in `Λ(G)` with `radialVerts C = S`. -/
theorem lem_separating_of_isMinVertexCut (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    {S : Set V} (hS : IsMinVertexCut G S) :
    ∃ C : List (V ⊕ Face M), IsGSeparatingCycle h2 M C ∧ radialVerts C = S := by
  classical
  have _ : Finite (Face M) := finite_face M
  let _ : Fintype (V ⊕ Face M) := Fintype.ofFinite (V ⊕ Face M)
  have _ : Finite G.Dart := M.finite_dart
  have hS_cut : IsVertexCut G S := (isMinVertexCut_iff.mp hS).1
  rw [isVertexCut_iff] at hS_cut
  change ¬ ∀ x y : ↑(Sᶜ : Set V), (G.induce Sᶜ).Reachable x y at hS_cut
  push Not at hS_cut
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hab_not⟩ := hS_cut
  let A : Set V := {x : V | ∃ hx : x ∉ S, (G.induce Sᶜ).Reachable ⟨a₀, ha₀⟩ ⟨x, hx⟩}
  have ha₀_A : a₀ ∈ A := ⟨ha₀, .refl _⟩
  have hb₀_nA : b₀ ∉ A := fun ⟨_, hr⟩ ↦ hab_not hr
  have hA_disj_S : ∀ x : V, x ∈ A → x ∉ S := fun _ ⟨hx, _⟩ ↦ hx
  have hno_cross : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∉ S → y ∈ A := by
    intro x y hxy ⟨hx, hrx⟩ hy
    exact ⟨hy, hrx.trans (Adj.reachable (G := G.induce Sᶜ) hxy)⟩
  -- Define the `ZMod 2` face coloring `χA` on `augRadialMap h2 M`.
  let eTri : G.Dart ≃ Face (augRadialMap h2 M) := Equiv.ofBijective _ (triFace_bijective h2 M)
  let χA : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦
    let d := eTri.symm F
    if d.fst ∈ A ∨ d.snd ∈ A then 1 else 0
  have hχA_tri : ∀ d : G.Dart, χA (triFace h2 M d) = if d.fst ∈ A ∨ d.snd ∈ A then 1 else 0 := by
    intro d
    change (if (eTri.symm (eTri d)).fst ∈ A ∨ (eTri.symm (eTri d)).snd ∈ A then (1 : ZMod 2)
      else 0) = _
    rw [Equiv.symm_apply_apply]
  have hjump_g : ∀ d : G.Dart,
      χA (faceOf (augRadialMap h2 M) (gDart M d)) -
        χA (faceOf (augRadialMap h2 M) (gDart M d).symm) = 0 := by
    intro d
    rw [gDart_symm, faceOf_gDart, faceOf_gDart, hχA_tri, hχA_tri]
    have hiff : (d.fst ∈ A ∨ d.snd ∈ A) ↔ (d.symm.fst ∈ A ∨ d.symm.snd ∈ A) := or_comm
    simp only [hiff, sub_self]
  have hjump_rad_zero : ∀ d : G.Dart, d.fst ∉ S →
      χA (faceOf (augRadialMap h2 M) (outDart M d)) -
        χA (faceOf (augRadialMap h2 M) (outDart M d).symm) = 0 := by
    intro d hnS
    rw [outDart_symm, faceOf_outDart, faceOf_inDart, hχA_tri, hχA_tri]
    have hsnd_prev : (M.facePerm⁻¹ d).snd = d.fst := by
      have h1 := M.facePerm_fst (M.facePerm⁻¹ d)
      rw [show M.facePerm (M.facePerm⁻¹ d) = d from Equiv.apply_symm_apply M.facePerm d] at h1
      exact h1.symm
    by_cases hvA : d.fst ∈ A
    · simp only [hsnd_prev, hvA, or_true, true_or, ↓reduceIte, sub_self]
    · have h1 : (M.facePerm⁻¹ d).fst ∉ A := fun hA ↦
        hvA (hno_cross (by rw [← hsnd_prev]; exact (M.facePerm⁻¹ d).adj) hA hnS)
      have h2' : d.snd ∉ A := fun hA ↦ hvA (hno_cross d.adj.symm hA hnS)
      simp only [hsnd_prev, hvA, h1, h2', or_self, ↓reduceIte, sub_self]
  -- Define the boundary subgraph `Hbdy ≤ radialGraph M` of edges where `χA` jumps by `1`.
  let Hbdy : SimpleGraph (V ⊕ Face M) :=
    { Adj := fun x y ↦ ∃ hadj : (augRadialGraph M).Adj x y,
        χA (faceOf (augRadialMap h2 M) ⟨(x, y), hadj⟩) -
          χA (faceOf (augRadialMap h2 M) ⟨(y, x), hadj.symm⟩) ≠ 0
      symm := ⟨fun x y ⟨hadj, hne⟩ ↦ ⟨hadj.symm, fun h0 ↦ hne (by
        have : χA (faceOf (augRadialMap h2 M) ⟨(y, x), hadj.symm⟩) =
            χA (faceOf (augRadialMap h2 M) ⟨(x, y), hadj⟩) := sub_eq_zero.mp h0
        rw [this, sub_self])⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ ↦ (augRadialGraph M).loopless.irrefl x hadj⟩ }
  have hHbdy_le_rad : Hbdy ≤ radialGraph M := by
    intro x y ⟨hadj, hne⟩
    rcases x with u | f <;> rcases y with v | g
    · exact absurd (hjump_g ⟨(u, v), hadj⟩) hne
    · exact hadj
    · exact hadj
    · exact hadj
  have hHbdy_vert_in_S : ∀ u : V, ∀ f : Face M, Hbdy.Adj (.inl u) (.inr f) → u ∈ S := by
    rintro u f ⟨hadj, hne⟩
    by_contra hnS
    obtain ⟨d, rfl, rfl⟩ := (vertexIncidentFace_iff M).mp hadj
    exact hne (hjump_rad_zero d hnS)
  -- Every vertex of `Hbdy` has even degree (telescoping sum of `ZMod 2` jumps around `rot`).
  have hHbdy_even : ∀ z : V ⊕ Face M, Even (Hbdy.degree z) := by
    intro z
    have hdeg_zmod : (Hbdy.degree z : ZMod 2) = 0 := by
      let M_R := augRadialMap h2 M
      have _ : Finite (augRadialGraph M).Dart := M_R.finite_dart
      let _ : Fintype (augRadialGraph M).Dart := Fintype.ofFinite _
      let Dz : Finset (augRadialGraph M).Dart := Finset.univ.filter fun e ↦ e.fst = z
      have hdeg_eq : (Hbdy.degree z : ZMod 2) =
          ∑ e ∈ Dz, (χA (faceOf M_R e) - χA (faceOf M_R e.symm)) := by
        rw [SimpleGraph.degree]
        have hcard_eq : (Hbdy.neighborFinset z).card =
            (Dz.filter fun e ↦ χA (faceOf M_R e) - χA (faceOf M_R e.symm) ≠ 0).card := by
          refine Finset.card_bij (fun y hy ↦ ⟨(z, y), ((mem_neighborFinset Hbdy z y).mp hy).1⟩)
            (fun y hy ↦ by
              simp only [Finset.mem_filter, Dz, Finset.mem_univ, true_and]
              exact ((mem_neighborFinset Hbdy z y).mp hy).2)
            (fun y₁ _ y₂ _ heq ↦ congrArg (fun d : (augRadialGraph M).Dart ↦ d.snd) heq)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Dz, Finset.mem_univ, true_and] at he
              rcases e with ⟨⟨x, y⟩, hadj⟩
              rcases he with ⟨h1, h2'⟩
              dsimp only at h1
              subst h1
              exact ⟨y, (mem_neighborFinset Hbdy x y).mpr ⟨hadj, h2'⟩, rfl⟩)
        rw [hcard_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hval : ∀ a : ZMod 2, (if a ≠ 0 then (1 : ZMod 2) else 0) = a := by decide
        exact hval _
      rw [hdeg_eq, Finset.sum_sub_distrib]
      have hrot_bij : ∑ e ∈ Dz, χA (faceOf M_R e.symm) = ∑ e ∈ Dz, χA (faceOf M_R e) := by
        refine Finset.sum_bij (fun e _ ↦ M_R.rot e)
          (fun e he ↦ by
            simp only [Dz, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact (M_R.rot_fst e).trans he)
          (fun e₁ _ e₂ _ h ↦ M_R.rot.injective h)
          (fun e he ↦ ⟨M_R.rot⁻¹ e, by
            simp only [Dz, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            have h1 := M_R.rot_fst (M_R.rot⁻¹ e)
            rw [show M_R.rot (M_R.rot⁻¹ e) = e from Equiv.apply_symm_apply M_R.rot e] at h1
            exact h1.symm.trans he, Equiv.apply_symm_apply M_R.rot e⟩)
          (fun e _ ↦ by
            have h1 : M_R.facePerm e.symm = M_R.rot e := by
              rw [M_R.facePerm_apply, Dart.symm_symm]
            rw [← h1, faceOf_facePerm])
      rw [hrot_bij, sub_self]
    have h2dvd : 2 ∣ Hbdy.degree z := (ZMod.natCast_eq_zero_iff (Hbdy.degree z) 2).mp hdeg_zmod
    exact even_iff_two_dvd.mpr h2dvd
  -- Decompose `Hbdy` into edge-disjoint simple cycles `Cs`.
  obtain ⟨Cs, hCs_cyc, hCs_disj, hCs_cov⟩ := even_degree_cycle_decomp Hbdy hHbdy_even
  have hCs_aug : ∀ C ∈ Cs, IsSimpleCycleList (augRadialGraph M) C := fun C hC ↦ by
    have h1 := hCs_cyc C hC
    rw [isSimpleCycleList_iff] at h1 ⊢
    exact ⟨h1.1, h1.2.1, fun i hi ↦ (radialGraph_le_augRadialGraph M) (hHbdy_le_rad (h1.2.2 i hi))⟩
  have hCs_rad : ∀ C ∈ Cs, IsSimpleCycleList (radialGraph M) C := fun C hC ↦ by
    have h1 := hCs_cyc C hC
    rw [isSimpleCycleList_iff] at h1 ⊢
    exact ⟨h1.1, h1.2.1, fun i hi ↦ hHbdy_le_rad (h1.2.2 i hi)⟩
  have hCs_sub_S : ∀ C ∈ Cs, radialVerts C ⊆ S := by
    intro C hC v hv
    have hc := hCs_cyc C hC
    rw [isSimpleCycleList_iff] at hc
    obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv
    have hadj := hc.2.2 i hi
    rw [hvi] at hadj
    cases hnxt : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
    | inl w => exact absurd (hHbdy_le_rad (by rwa [hnxt] at hadj)) (radialGraph_adj_inl_inl M v w)
    | inr f => exact hHbdy_vert_in_S v f (by rwa [hnxt] at hadj)
  -- Pick a `JordanPartition` for each `C ∈ Cs`, and form the `ZMod 2` sum of their face indicators.
  have hJ_ex : ∀ C : List (V ⊕ Face M), C ∈ Cs →
      Nonempty (JordanPartition (augRadialMap h2 M) C) := fun C hC ↦
    exists_jordanPartition (augRadialGraph_connected h2 M) (augRadialMap h2 M) (hCs_aug C hC)
  let Jof : ∀ C : List (V ⊕ Face M), C ∈ Cs → JordanPartition (augRadialMap h2 M) C :=
    fun C hC ↦ Classical.choice (hJ_ex C hC)
  let χSum : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦
    (Cs.attach.map fun ⟨C, hC⟩ ↦ if (Jof C hC).faceSide F then (1 : ZMod 2) else 0).sum
  have hJ_jump : ∀ (C : List (V ⊕ Face M)) (hC : C ∈ Cs) (e : (augRadialGraph M).Dart),
      (if (Jof C hC).faceSide (faceOf (augRadialMap h2 M) e) then (1 : ZMod 2) else 0) -
        (if (Jof C hC).faceSide (faceOf (augRadialMap h2 M) e.symm) then (1 : ZMod 2) else 0) =
        if e.edge ∈ cycleEdges C then 1 else 0 := by
    intro C hC e
    by_cases he : e.edge ∈ cycleEdges C
    · simp only [he, ↓reduceIte]
      rcases he with ⟨i, hi, hedge⟩
      have hc := hCs_aug C hC
      rw [isSimpleCycleList_iff] at hc
      have hsides := (Jof C hC).cycle_dart_sides i hi (hc.2.2 i hi)
      rcases Sym2.eq_iff.mp hedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have heq : e = ⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))),
            hc.2.2 i hi⟩ := by apply Dart.ext; exact Prod.ext h1 h2'
        rw [heq, hsides.1, hsides.2]; decide
      · have heq : e.symm = ⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))),
            hc.2.2 i hi⟩ := by apply Dart.ext; exact Prod.ext h2' h1
        have heq' : e = (⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))),
            hc.2.2 i hi⟩ : (augRadialGraph M).Dart).symm := by rw [← heq, Dart.symm_symm]
        rw [heq', Dart.symm_symm, hsides.1, hsides.2]; decide
    · simp only [he, ↓reduceIte]
      have hsame := (Jof C hC).noncycle_edge_same_side e (fun i hi h ↦ he ⟨i, hi, h⟩)
      rw [hsame, sub_self]
  have hsame_jump : ∀ e : (augRadialGraph M).Dart,
      χA (faceOf (augRadialMap h2 M) e) - χA (faceOf (augRadialMap h2 M) e.symm) =
        χSum (faceOf (augRadialMap h2 M) e) - χSum (faceOf (augRadialMap h2 M) e.symm) := by
    intro e
    have hsum_sub : ∀ (L : List (Subtype (· ∈ Cs))) (f g : Subtype (· ∈ Cs) → ZMod 2),
        (L.map f).sum - (L.map g).sum = (L.map fun x ↦ f x - g x).sum := by
      intro L f g
      induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    dsimp only [χSum]
    rw [hsum_sub]
    have hmap_eq' : (Cs.attach.map fun x ↦
        (if (Jof x.1 x.2).faceSide (faceOf (augRadialMap h2 M) e) then (1 : ZMod 2) else 0) -
        (if (Jof x.1 x.2).faceSide (faceOf (augRadialMap h2 M) e.symm) then (1 : ZMod 2) else 0)) =
        Cs.attach.map fun x ↦ if e.edge ∈ cycleEdges x.1 then (1 : ZMod 2) else 0 :=
      List.map_congr_left fun x _ ↦ hJ_jump x.1 x.2 e
    rw [hmap_eq']
    have hsum_disj : ∀ (L : List (List (V ⊕ Face M))),
        L.Pairwise (fun C₁ C₂ ↦ Disjoint (cycleEdges C₁) (cycleEdges C₂)) →
        (L.map fun C ↦ if e.edge ∈ cycleEdges C then (1 : ZMod 2) else 0).sum =
          if ∃ C ∈ L, e.edge ∈ cycleEdges C then 1 else 0 := by
      intro L hpw
      induction L with
      | nil => simp
      | cons C L' ih =>
        rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
        simp only [List.map_cons, List.sum_cons, ih htail, List.mem_cons, exists_eq_or_imp]
        by_cases hC : e.edge ∈ cycleEdges C
        · have hnot : ¬ ∃ C' ∈ L', e.edge ∈ cycleEdges C' := by
            rintro ⟨C', hC', he'⟩
            exact Set.disjoint_left.mp (hhead C' hC') hC he'
          simp [hC, hnot]
        · simp [hC]
    have hattach : (Cs.attach.map fun x ↦ if e.edge ∈ cycleEdges x.1 then (1 : ZMod 2) else 0) =
        Cs.map fun C ↦ if e.edge ∈ cycleEdges C then (1 : ZMod 2) else 0 := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rw [hattach, hsum_disj Cs hCs_disj]
    by_cases hmem : e.edge ∈ Hbdy.edgeSet
    · have hex : ∃ C ∈ Cs, e.edge ∈ cycleEdges C := (hCs_cov e.edge).mp hmem
      simp only [hex, ↓reduceIte]
      have hne : χA (faceOf (augRadialMap h2 M) e) -
          χA (faceOf (augRadialMap h2 M) e.symm) ≠ 0 := by
        rcases e with ⟨⟨x, y⟩, hadj⟩
        exact hmem.2
      have hval : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact hval _ hne
    · have hnot : ¬ ∃ C ∈ Cs, e.edge ∈ cycleEdges C := fun h ↦ hmem ((hCs_cov e.edge).mpr h)
      simp only [hnot, ↓reduceIte]
      by_contra hne
      rcases e with ⟨⟨x, y⟩, hadj⟩
      exact hmem ⟨hadj, hne⟩
  have hconst := faceColor_sub_const_of_same_jump (augRadialGraph_connected h2 M)
    (augRadialMap h2 M) χA χSum hsame_jump
  -- Pick darts `d_a` at `a₀ ∈ A` and `d_b` at `b₀ ∉ A ∪ S`.
  obtain ⟨u_a, _, hadj_a⟩ := h2.exists_adj_compl_of_two a₀ a₀
  obtain ⟨u_b, _, hadj_b⟩ := h2.exists_adj_compl_of_two b₀ b₀
  let da : G.Dart := ⟨(a₀, u_a), hadj_a⟩
  let db : G.Dart := ⟨(b₀, u_b), hadj_b⟩
  have hχA_a : χA (triFace h2 M da) = 1 := by simp [hχA_tri, da, ha₀_A]
  have hχA_b : χA (triFace h2 M db) = 0 := by
    have hub_nA : u_b ∉ A := fun hA ↦ hb₀_nA (hno_cross hadj_b.symm hA hb₀)
    simp [hχA_tri, db, hb₀_nA, hub_nA]
  have hsum_ne : χSum (triFace h2 M da) ≠ χSum (triFace h2 M db) := by
    intro heq
    have hc := hconst (triFace h2 M da) (triFace h2 M db)
    rw [hχA_a, hχA_b, heq] at hc
    have h10 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = 1 - χSum (triFace h2 M db) + χSum (triFace h2 M db) := by ring
        _ = 0 - χSum (triFace h2 M db) + χSum (triFace h2 M db) := by rw [hc]
        _ = 0 := by ring
    exact absurd h10 (by decide)
  -- Therefore some `C ∈ Cs` has different `faceSide` on `triFace da` and `triFace db`.
  have hex_C : ∃ (C : List (V ⊕ Face M)) (hC : C ∈ Cs),
      (Jof C hC).faceSide (triFace h2 M da) ≠ (Jof C hC).faceSide (triFace h2 M db) := by
    by_contra hall
    push Not at hall
    apply hsum_ne
    dsimp only [χSum]
    congr 1
    exact List.map_congr_left fun ⟨C, hC⟩ _ ↦ by rw [hall C hC]
  obtain ⟨C, hC, hdiff⟩ := hex_C
  have hsubS : radialVerts C ⊆ S := hCs_sub_S C hC
  have ha₀_nC : (.inl a₀ : V ⊕ Face M) ∉ C := fun h ↦ ha₀ (hsubS h)
  have hb₀_nC : (.inl b₀ : V ⊕ Face M) ∉ C := fun h ↦ hb₀ (hsubS h)
  have hside_a : (Jof C hC).faceSide (triFace h2 M da) = (Jof C hC).vertSide (.inl a₀) ha₀_nC :=
    (Jof C hC).incident_face_eq_vertSide ha₀_nC
      ((vertexIncidentFace_triFace_iff h2 M da (.inl a₀)).mpr (Or.inl rfl))
  have hside_b : (Jof C hC).faceSide (triFace h2 M db) = (Jof C hC).vertSide (.inl b₀) hb₀_nC :=
    (Jof C hC).incident_face_eq_vertSide hb₀_nC
      ((vertexIncidentFace_triFace_iff h2 M db (.inl b₀)).mpr (Or.inl rfl))
  rw [hside_a, hside_b] at hdiff
  have hsep : IsGSeparatingCycle h2 M C := by
    rw [isGSeparatingCycle_iff]
    refine ⟨hCs_rad C hC, Jof C hC, ?_⟩
    cases hsa : (Jof C hC).vertSide (.inl a₀) ha₀_nC <;>
      cases hsb : (Jof C hC).vertSide (.inl b₀) hb₀_nC
    · exact (hdiff (hsa.trans hsb.symm)).elim
    · exact ⟨⟨a₀, ha₀_nC, hsa⟩, ⟨b₀, hb₀_nC, hsb⟩⟩
    · exact ⟨⟨b₀, hb₀_nC, hsb⟩, ⟨a₀, ha₀_nC, hsa⟩⟩
    · exact (hdiff (hsa.trans hsb.symm)).elim
  have hcutC : IsVertexCut G (radialVerts C) := hsep.isVertexCut
  have heqS : radialVerts C = S := by
    have hle := (isMinVertexCut_iff.mp hS).2 (radialVerts C) hcutC
    rw [← (Set.toFinite S).cast_ncard_eq, ← (Set.toFinite (radialVerts C)).cast_ncard_eq] at hle
    exact Set.eq_of_subset_of_ncard_le hsubS (by exact_mod_cast hle) (Set.toFinite S)
  exact ⟨C, hsep, heqS⟩

/-- **Lemma 4 (`lem:separating`, `main.tex:312-318`)**: minimum vertex cuts correspond to
`G`-separating cycles in `Λ(G)`. -/
theorem lem_separating (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    (∀ S : Set V, IsMinVertexCut G S →
      ∃ C : List (V ⊕ Face M), IsGSeparatingCycle h2 M C ∧ radialVerts C = S) ∧
    (∀ C : List (V ⊕ Face M), IsGSeparatingCycle h2 M C → IsVertexCut G (radialVerts C)) :=
  ⟨fun _ hS ↦ lem_separating_of_isMinVertexCut h2 M hS, fun _ hC ↦ hC.isVertexCut⟩

end SeparatingCycles

/-! ### 3. Lemma 5 (`lem:nonsep`) and 3-Connected Face-Boundary Lemmas -/

section NonSeparatingAndThreeConnected

variable {V : Type*} [Finite V] {G : SimpleGraph V}

omit [Finite V] in
private lemma mem_support_reverse_iff {u v w : V} {p : G.Walk u v} :
    w ∈ p.reverse.support ↔ w ∈ p.support := by
  rw [Walk.support_reverse, List.mem_reverse]

omit [Finite V] in
private lemma end_mem_support_tail_of_ne {a b : V} (r : G.Walk a b) (hne : a ≠ b) :
    b ∈ r.support.tail := by
  cases r with
  | nil => exact (hne rfl).elim
  | cons _ rest => simp

omit [Finite V] in
private lemma mem_support_tail_of_ne {a b z : V} (r : G.Walk a b) (hz : z ∈ r.support)
    (hne : z ≠ a) : z ∈ r.support.tail := by
  cases r with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hne hz).elim
  | cons _ rest =>
    simp only [Walk.support_cons, List.mem_cons, hne, false_or] at hz
    simp [hz]

omit [Finite V] in
private lemma support_eq_takeUntil_append_tail [DecidableEq V] {a b c : V}
    (p : G.Walk a c) (hb : b ∈ p.support) :
    p.support = (p.takeUntil b hb).support ++ (p.dropUntil b hb).support.tail := by
  have h := congrArg Walk.support (Walk.take_spec p hb)
  rw [Walk.support_append] at h
  exact h.symm

omit [Finite V] in
/-- Helper: every vertex `w ≠ x` on a path `p.takeUntil x hx` is reachable from `u` inside
`{z ∈ (p.takeUntil x hx).support | z ≠ x}`. -/
private lemma walk_takeUntil_prefix_connected [DecidableEq V] {u v x : V} {p : G.Walk u v}
    (hp : p.IsPath) (hx : x ∈ p.support) (hux : u ≠ x) :
    let Q := p.takeUntil x hx
    let S : Set V := {z : V | z ∈ Q.support ∧ z ≠ x}
    (G.induce S).Connected ∧ u ∈ S ∧ ∃ y ∈ S, G.Adj y x := by
  let Q := p.takeUntil x hx
  have hQ_path : Q.IsPath := hp.takeUntil hx
  let S : Set V := {z : V | z ∈ Q.support ∧ z ≠ x}
  have huS : u ∈ S := ⟨Walk.start_mem_support Q, hux⟩
  -- For any `w ∈ S`, `Q.takeUntil w hw` stays inside `S` because `Q` is a path ending at `x`!
  have hreach_u : ∀ w : S, (G.induce S).Reachable ⟨u, huS⟩ w := by
    rintro ⟨w, hw_mem, hw_ne⟩
    let Qw := Q.takeUntil w hw_mem
    have hQw_sub : ∀ z ∈ Qw.support, z ∈ S := by
      intro z hz
      refine ⟨Walk.support_takeUntil_subset_support Q hw_mem hz, fun hzx ↦ ?_⟩
      have hnd : Q.support.Nodup := hQ_path.support_nodup
      have hsupp : Q.support = Qw.support ++ (Q.dropUntil w hw_mem).support.tail :=
        support_eq_takeUntil_append_tail Q hw_mem
      have hx_tail : x ∈ (Q.dropUntil w hw_mem).support.tail :=
        end_mem_support_tail_of_ne (Q.dropUntil w hw_mem) hw_ne
      rw [hsupp, List.nodup_append] at hnd
      exact hnd.2.2 z hz x hx_tail hzx
    have hlift : ∃ r : (G.induce S).Walk ⟨u, huS⟩ ⟨w, ⟨hw_mem, hw_ne⟩⟩, True := by
      have hind : ∀ {a b : V} (r : G.Walk a b) (hr : ∀ z ∈ r.support, z ∈ S),
          (G.induce S).Reachable ⟨a, hr a (Walk.start_mem_support r)⟩
            ⟨b, hr b (Walk.end_mem_support r)⟩ := by
        intro a b r
        induction r with
        | nil => intro _; exact .refl _
        | @cons a b c hab rest ih =>
          intro hr
          have ha : a ∈ S := hr a (by simp)
          have hrest : ∀ z ∈ rest.support, z ∈ S := fun z hz ↦ hr z (by simp [hz])
          exact (Adj.reachable (G := G.induce S) (u := ⟨a, ha⟩)
            (v := ⟨b, hrest b (Walk.start_mem_support rest)⟩) hab).trans (ih hrest)
      obtain ⟨r⟩ := hind Qw hQw_sub
      exact ⟨r, trivial⟩
    obtain ⟨r, _⟩ := hlift
    exact ⟨r⟩
  have hconn : (G.induce S).Connected :=
    @Connected.mk _ _ (fun a b ↦ (hreach_u a).symm.trans (hreach_u b)) ⟨⟨u, huS⟩⟩
  -- Penultimate vertex of `Q` lies in `S` and is adjacent to `x`.
  have hex_adj : ∃ y ∈ S, G.Adj y x := by
    cases hrev : Q.reverse with
    | nil => exact (hux rfl).elim
    | @cons _ y _ hxy rest =>
      have hy_mem : y ∈ Q.support := by
        rw [← mem_support_reverse_iff, hrev]; simp
      have hy_ne : y ≠ x := hxy.ne'
      exact ⟨y, ⟨hy_mem, hy_ne⟩, hxy.symm⟩
  exact ⟨hconn, huS, hex_adj⟩

/-- **Lemma 5 (`lem:nonsep`, `main.tex:376-422`)**: if `G` is `3`-vertex-connected, then no
`G`-facial cycle `C` in `Λ(G)` is `G`-separating. -/
theorem lem_nonsep (h3 : G.IsVertexConnected 3) (M : PlanarMap G) {C : List (V ⊕ Face M)}
    (hfac : IsGFacialCycle M C) :
    ¬ IsGSeparatingCycle (h3.anti (by decide)) M C := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  intro hsep
  rw [isGFacialCycle_iff] at hfac
  obtain ⟨_, f, hf_inc⟩ := hfac
  have hsep' := hsep
  rw [isGSeparatingCycle_iff] at hsep'
  rcases hsep' with ⟨_, J, ⟨u, hu, huF⟩, ⟨v, hv, hvT⟩⟩
  have huv_ne : u ≠ v := fun h ↦ by
    subst h; rw [huF] at hvT; exact Bool.false_ne_true hvT
  have hnot_reach : ¬ (G.induce (radialVerts C)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro ⟨p⟩
    have hr : ((augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C}ᶜ)).Reachable
        ⟨.inl u, hu⟩ ⟨.inl v, hv⟩ :=
      ⟨p.map (⟨fun x ↦ ⟨.inl x.1, x.2⟩, fun hab ↦ hab⟩ :
        G.induce (radialVerts C)ᶜ →g (augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C}ᶜ))⟩
    exact J.not_reachable_of_ne_side hu hv (by rw [huF, hvT]; decide) hr
  -- By Menger's theorem (`isVertexReachable_iff_exists_paths`), get 3 internally disjoint `u-v`
  -- paths.
  obtain ⟨P, hP_path, hP_disj⟩ :=
    (isVertexReachable_iff_exists_paths 3).mp (h3.isVertexReachable u v)
  -- Each `P i` must meet `radialVerts C` at some internal vertex `x i`.
  have hx_ex : ∀ i : Fin 3, ∃ x ∈ (P i).support, x ∈ radialVerts C := by
    intro i
    by_contra hnone
    push Not at hnone
    have hind : ∀ {a b : V} (r : G.Walk a b) (hr : ∀ z ∈ r.support, z ∉ radialVerts C),
        (G.induce (radialVerts C)ᶜ).Reachable ⟨a, hr a (Walk.start_mem_support r)⟩
          ⟨b, hr b (Walk.end_mem_support r)⟩ := by
      intro a b r
      induction r with
      | nil => intro _; exact .refl _
      | @cons a b c hab rest ih =>
        intro hr
        have ha : a ∉ radialVerts C := hr a (by simp)
        have hrest : ∀ z ∈ rest.support, z ∉ radialVerts C := fun z hz ↦ hr z (by simp [hz])
        exact (Adj.reachable (G := G.induce (radialVerts C)ᶜ) (u := ⟨a, ha⟩)
          (v := ⟨b, hrest b (Walk.start_mem_support rest)⟩) hab).trans (ih hrest)
    exact hnot_reach (hind (P i) hnone)
  let x : Fin 3 → V := fun i ↦ (hx_ex i).choose
  have hx_mem : ∀ i : Fin 3, x i ∈ (P i).support := fun i ↦ (hx_ex i).choose_spec.1
  have hx_S : ∀ i : Fin 3, x i ∈ radialVerts C := fun i ↦ (hx_ex i).choose_spec.2
  have hx_ne_u : ∀ i : Fin 3, x i ≠ u := fun i h ↦ hu (h ▸ hx_S i)
  have hx_ne_v : ∀ i : Fin 3, x i ≠ v := fun i h ↦ hv (h ▸ hx_S i)
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hdisj := (Walk.internallyDisjoint_def.mp (hP_disj hne)) (x i) (hx_mem i) (hij ▸ hx_mem j)
    rcases hdisj with h1 | h2'
    · exact hx_ne_u i h1
    · exact hx_ne_v i h2'
  -- Build a `K_{3,3}`-minor in `augRadialGraph M`!
  let prefSet : Fin 3 → Set V := fun i ↦
    {z : V | z ∈ ((P i).takeUntil (x i) (hx_mem i)).support ∧ z ≠ x i}
  let suffSet : Fin 3 → Set V := fun i ↦
    {z : V | z ∈ ((P i).reverse.takeUntil (x i) (mem_support_reverse_iff.mpr (hx_mem i))).support ∧
      z ≠ x i}
  have hpref_sub : ∀ i z, z ∈ prefSet i → z ∈ (P i).support := fun i z hz ↦
    Walk.support_takeUntil_subset_support _ _ hz.1
  have hsuff_sub : ∀ i z, z ∈ suffSet i → z ∈ (P i).support := fun i z hz ↦
    mem_support_reverse_iff.mp (Walk.support_takeUntil_subset_support _ _ hz.1)
  have hpref_ne_v : ∀ i z, z ∈ prefSet i → z ≠ v := by
    intro i z hz hzv
    have hnd := (hP_path i).support_nodup
    have hsupp := support_eq_takeUntil_append_tail (P i) (hx_mem i)
    have hv_tail : v ∈ ((P i).dropUntil (x i) (hx_mem i)).support.tail :=
      end_mem_support_tail_of_ne ((P i).dropUntil (x i) (hx_mem i)) (hx_ne_v i)
    rw [hsupp, List.nodup_append] at hnd
    exact hnd.2.2 z hz.1 v hv_tail hzv
  have hsuff_ne_u : ∀ i z, z ∈ suffSet i → z ≠ u := by
    intro i z hz hzu
    have hrev_path : (P i).reverse.IsPath := (hP_path i).reverse
    have hx_rev : x i ∈ (P i).reverse.support := mem_support_reverse_iff.mpr (hx_mem i)
    have hnd := hrev_path.support_nodup
    have hsupp := support_eq_takeUntil_append_tail (P i).reverse hx_rev
    have hu_tail : u ∈ ((P i).reverse.dropUntil (x i) hx_rev).support.tail :=
      end_mem_support_tail_of_ne ((P i).reverse.dropUntil (x i) hx_rev) (hx_ne_u i)
    rw [hsupp, List.nodup_append] at hnd
    exact hnd.2.2 z hz.1 u hu_tail hzu
  have hpref_disj_suff : ∀ i j z, z ∈ prefSet i → z ∈ suffSet j → False := by
    intro i j z hpi hsj
    by_cases hij : i = j
    · subst hij
      have hx_rev : x i ∈ (P i).reverse.support := mem_support_reverse_iff.mpr (hx_mem i)
      have hdecomp := Walk.take_spec (P i) (hx_mem i)
      have hnd := (hP_path i).support_nodup
      have hsupp := support_eq_takeUntil_append_tail (P i) (hx_mem i)
      have hrev_eq : ((P i).reverse.takeUntil (x i) hx_rev).support ⊆
          ((P i).dropUntil (x i) (hx_mem i)).support := by
        intro w hw
        have hR_rev_mem : w ∈ ((P i).dropUntil (x i) (hx_mem i)).reverse.support := by
          have hP_rev : (P i).reverse = ((P i).dropUntil (x i) (hx_mem i)).reverse.append
              ((P i).takeUntil (x i) (hx_mem i)).reverse := by
            rw [← Walk.reverse_append, hdecomp]
          have htake_eq : (P i).reverse.takeUntil (x i) hx_rev =
              ((P i).dropUntil (x i) (hx_mem i)).reverse := by
            have hgen : ∀ {a b c : V} (r : G.Walk a b) (s : G.Walk b c)
                (hnd' : (r.append s).support.Nodup) (hb : b ∈ (r.append s).support),
                (r.append s).takeUntil b hb = r := by
              intro a b c r
              induction r with
              | nil => intro s _ hb; simp
              | @cons a d b had rest ih =>
                intro s hnd' hb
                simp only [Walk.cons_append]
                have hne : a ≠ b := by
                  intro hab; subst hab
                  simp only [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd'
                  exact hnd'.1 ((Walk.support_append rest s).symm ▸
                    List.mem_append_left _ (Walk.end_mem_support rest))
                simp only [Walk.takeUntil, hne, ↓reduceDIte]
                congr 1
                apply ih s
                · simp only [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd'
                  exact hnd'.2
            have hnd_rev : (((P i).dropUntil (x i) (hx_mem i)).reverse.append
                ((P i).takeUntil (x i) (hx_mem i)).reverse).support.Nodup := by
              rw [← hP_rev]; exact (hP_path i).reverse.support_nodup
            have h1 := hgen ((P i).dropUntil (x i) (hx_mem i)).reverse
              ((P i).takeUntil (x i) (hx_mem i)).reverse hnd_rev
              (by rw [← hP_rev]; exact hx_rev)
            simpa only [← hP_rev] using h1
          rwa [htake_eq] at hw
        exact mem_support_reverse_iff.mp hR_rev_mem
      have hz_drop : z ∈ ((P i).dropUntil (x i) (hx_mem i)).support := hrev_eq hsj.1
      have hz_tail : z ∈ ((P i).dropUntil (x i) (hx_mem i)).support.tail :=
        mem_support_tail_of_ne ((P i).dropUntil (x i) (hx_mem i)) hz_drop hpi.2
      rw [hsupp, List.nodup_append] at hnd
      exact hnd.2.2 z hpi.1 z hz_tail rfl
    · have hdisj := (Walk.internallyDisjoint_def.mp (hP_disj hij)) z
        (hpref_sub i z hpi) (hsuff_sub j z hsj)
      rcases hdisj with hzu | hzv
      · exact hsuff_ne_u j z hsj hzu
      · exact hpref_ne_v i z hpi hzv
  let B : Fin 3 ⊕ Fin 3 → Set (V ⊕ Face M)
    | .inl ⟨0, _⟩ => {w | ∃ z, (∃ i : Fin 3, z ∈ prefSet i) ∧ w = .inl z}
    | .inl ⟨1, _⟩ => {w | ∃ z, (∃ i : Fin 3, z ∈ suffSet i) ∧ w = .inl z}
    | .inl ⟨2, _⟩ => {.inr f}
    | .inr i => {.inl (x i)}
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (augRadialGraph M) := by
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · rintro (⟨a, ha⟩ | i)
      · interval_cases a
        · exact ⟨.inl u, u, ⟨⟨0, by decide⟩, (walk_takeUntil_prefix_connected (hP_path 0)
            (hx_mem 0) (hx_ne_u 0).symm).2.1⟩, rfl⟩
        · exact ⟨.inl v, v, ⟨⟨0, by decide⟩, (walk_takeUntil_prefix_connected (hP_path 0).reverse
            (mem_support_reverse_iff.mpr (hx_mem 0)) (hx_ne_v 0).symm).2.1⟩, rfl⟩
        · exact ⟨.inr f, rfl⟩
      · exact ⟨.inl (x i), rfl⟩
    · rintro (⟨a, ha⟩ | i)
      · interval_cases a
        · have huB : (.inl u : V ⊕ Face M) ∈ B (.inl ⟨0, by decide⟩) :=
            ⟨u, ⟨0, (walk_takeUntil_prefix_connected (hP_path 0) (hx_mem 0)
              (hx_ne_u 0).symm).2.1⟩, rfl⟩
          have hreach_u : ∀ w : B (.inl ⟨0, by decide⟩),
              ((augRadialGraph M).induce (B (.inl ⟨0, by decide⟩))).Reachable ⟨.inl u, huB⟩ w := by
            rintro ⟨_, z, ⟨i, hz⟩, rfl⟩
            obtain ⟨hconn_i, hu_i, _⟩ :=
              walk_takeUntil_prefix_connected (hP_path i) (hx_mem i) (hx_ne_u i).symm
            obtain ⟨r⟩ := hconn_i.preconnected ⟨u, hu_i⟩ ⟨z, hz⟩
            exact ⟨r.map (⟨fun y ↦ ⟨.inl y.1, y.1, ⟨i, y.2⟩, rfl⟩, fun hab ↦ hab⟩ :
              G.induce (prefSet i) →g (augRadialGraph M).induce (B (.inl ⟨0, by decide⟩)))⟩
          exact @Connected.mk _ _ (fun a b ↦ (hreach_u a).symm.trans (hreach_u b)) ⟨⟨.inl u, huB⟩⟩
        · have hvB : (.inl v : V ⊕ Face M) ∈ B (.inl ⟨1, by decide⟩) :=
            ⟨v, ⟨0, (walk_takeUntil_prefix_connected (hP_path 0).reverse
              (mem_support_reverse_iff.mpr (hx_mem 0)) (hx_ne_v 0).symm).2.1⟩, rfl⟩
          have hreach_v : ∀ w : B (.inl ⟨1, by decide⟩),
              ((augRadialGraph M).induce (B (.inl ⟨1, by decide⟩))).Reachable ⟨.inl v, hvB⟩ w := by
            rintro ⟨_, z, ⟨i, hz⟩, rfl⟩
            obtain ⟨hconn_i, hv_i, _⟩ := walk_takeUntil_prefix_connected (hP_path i).reverse
              (mem_support_reverse_iff.mpr (hx_mem i)) (hx_ne_v i).symm
            obtain ⟨r⟩ := hconn_i.preconnected ⟨v, hv_i⟩ ⟨z, hz⟩
            exact ⟨r.map (⟨fun y ↦ ⟨.inl y.1, y.1, ⟨i, y.2⟩, rfl⟩, fun hab ↦ hab⟩ :
              G.induce (suffSet i) →g (augRadialGraph M).induce (B (.inl ⟨1, by decide⟩)))⟩
          exact @Connected.mk _ _ (fun a b ↦ (hreach_v a).symm.trans (hreach_v b)) ⟨⟨.inl v, hvB⟩⟩
        · exact @Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
            have : a = b := ha.trans hb.symm; subst this; exact .refl _) ⟨⟨.inr f, rfl⟩⟩
      · exact @Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := ha.trans hb.symm; subst this; exact .refl _) ⟨⟨.inl (x i), rfl⟩⟩
    · intro a b hab
      rw [Set.disjoint_left]
      intro w hwa hwb
      rcases a with ⟨a, ha⟩ | i <;> rcases b with ⟨b, hb⟩ | j
      · interval_cases a <;> interval_cases b
        · exact hab rfl
        · rcases hwa with ⟨z₁, ⟨i, hzi⟩, rfl⟩; rcases hwb with ⟨z₂, ⟨j, hzj⟩, hEq⟩
          exact hpref_disj_suff i j z₁ hzi (Sum.inl.inj hEq ▸ hzj)
        · rcases hwa with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr hwb
        · rcases hwa with ⟨z₁, ⟨i, hzi⟩, rfl⟩; rcases hwb with ⟨z₂, ⟨j, hzj⟩, hEq⟩
          exact hpref_disj_suff j i z₁ (Sum.inl.inj hEq ▸ hzj) hzi
        · exact hab rfl
        · rcases hwa with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr hwb
        · rcases hwb with ⟨_, _, hEq⟩; exact Sum.inr_ne_inl (hwa.symm.trans hEq)
        · rcases hwb with ⟨_, _, hEq⟩; exact Sum.inr_ne_inl (hwa.symm.trans hEq)
        · exact hab rfl
      · interval_cases a
        · rcases hwa with ⟨z, ⟨i, hzi⟩, rfl⟩
          have hzx : z = x j := Sum.inl.inj hwb
          subst hzx
          by_cases hij : i = j
          · subst hij; exact hzi.2 rfl
          · rcases (Walk.internallyDisjoint_def.mp (hP_disj hij)) (x j)
              (hpref_sub i (x j) hzi) (hx_mem j) with h1 | h2'
            · exact hx_ne_u j h1
            · exact hx_ne_v j h2'
        · rcases hwa with ⟨z, ⟨i, hzi⟩, rfl⟩
          have hzx : z = x j := Sum.inl.inj hwb
          subst hzx
          by_cases hij : i = j
          · subst hij; exact hzi.2 rfl
          · rcases (Walk.internallyDisjoint_def.mp (hP_disj hij)) (x j)
              (hsuff_sub i (x j) hzi) (hx_mem j) with h1 | h2'
            · exact hx_ne_u j h1
            · exact hx_ne_v j h2'
        · exact Sum.inr_ne_inl (hwa.symm.trans hwb)
      · interval_cases b
        · rcases hwb with ⟨z, ⟨j, hzj⟩, rfl⟩
          have hzx : z = x i := Sum.inl.inj hwa
          subst hzx
          by_cases hij : j = i
          · subst hij; exact hzj.2 rfl
          · rcases (Walk.internallyDisjoint_def.mp (hP_disj hij)) (x i)
              (hpref_sub j (x i) hzj) (hx_mem i) with h1 | h2'
            · exact hx_ne_u i h1
            · exact hx_ne_v i h2'
        · rcases hwb with ⟨z, ⟨j, hzj⟩, rfl⟩
          have hzx : z = x i := Sum.inl.inj hwa
          subst hzx
          by_cases hij : j = i
          · subst hij; exact hzj.2 rfl
          · rcases (Walk.internallyDisjoint_def.mp (hP_disj hij)) (x i)
              (hsuff_sub j (x i) hzj) (hx_mem i) with h1 | h2'
            · exact hx_ne_u i h1
            · exact hx_ne_v i h2'
        · exact Sum.inl_ne_inr (hwa.symm.trans hwb)
      · exact hab (congrArg Sum.inr (hx_inj (Sum.inl.inj (hwa.symm.trans hwb))))
    · intro a b hab
      have hsym : ∀ (i : Fin 3) (j : Fin 3),
          ∃ w₁ ∈ B (.inl i), ∃ w₂ ∈ B (.inr j), (augRadialGraph M).Adj w₁ w₂ := by
        rintro ⟨i, hi⟩ j
        interval_cases i
        · obtain ⟨_, _, y, hy, hyx⟩ :=
            walk_takeUntil_prefix_connected (hP_path j) (hx_mem j) (hx_ne_u j).symm
          exact ⟨.inl y, ⟨y, ⟨j, hy⟩, rfl⟩, .inl (x j), rfl, hyx⟩
        · obtain ⟨_, _, y, hy, hyx⟩ := walk_takeUntil_prefix_connected (hP_path j).reverse
            (mem_support_reverse_iff.mpr (hx_mem j)) (hx_ne_v j).symm
          exact ⟨.inl y, ⟨y, ⟨j, hy⟩, rfl⟩, .inl (x j), rfl, hyx⟩
        · exact ⟨.inr f, rfl, .inl (x j), rfl, hf_inc (x j) (hx_S j)⟩
      rcases a with i | j <;> rcases b with i' | j'
      · simp [completeBipartiteGraph] at hab
      · exact hsym i j'
      · obtain ⟨w₁, hw₁, w₂, hw₂, hadj⟩ := hsym i' j
        exact ⟨w₂, hw₂, w₁, hw₁, hadj.symm⟩
      · simp [completeBipartiteGraph] at hab
  exact (isWagnerPlanar_iff _).mp (augRadialGraph_isWagnerPlanar h2 M) |>.2 hminor

end NonSeparatingAndThreeConnected

end Papers.arxiv_2607_13677
