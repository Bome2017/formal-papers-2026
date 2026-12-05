module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ping Hu, Ting Lan, "On the Turán number of
   double stars", arXiv:2604.15806, https://arxiv.org/abs/2604.15806. Original paper copyright
   (c) 2026 Ping Hu, Ting Lan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15806.Defs
import PaperLib.Combinatorics.Ramsey.DoubleStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neighborhood Decomposition and Bounded-Order Degree Analysis for Connected Extremal Graphs

This module formalizes the neighborhood decomposition around a maximum-degree vertex and the
bounded-order degree analysis for connected extremal $S_{3,b}$-free graphs from Ping Hu and
Ting Lan, *On the Turán number of double stars*, `arXiv:2604.15806`, under standard Lean axioms.

## Source correspondence (`main0417.tex`)

* Section 3, neighborhood setup and `\label{clm:dvi}` (`clm_dvi`, `main0417.tex:259–343`):
  - Every boundary neighbor $v_i \in N_G(v_0)$ with $d_{V_2}(v_i) \ge 1$ has $d_G(v_i) \le b$ when
    $\Delta(G) \in \{b + 1, b + 2\}$.
* `\label{eq:b+2}`, and
  `\label{clm:nneq}` (`main0417.tex:345–436, 442–445, 643–646, 853`):
  - Induced-plus-crossing bound at $\Delta(G) = b + 2$
    (`card_edgeFinset_v1_add_cross_le_of_maxDegree_eq_add_two`) and exclusion of
    $\Delta(G) = b + 2$ for $n < 2(b + 4)$ (`maxDegree_le_add_one_of_lt_two_mul`).
  - Induced-plus-crossing and total edge bounds at $\Delta(G) = b + 1$
    (`two_mul_card_edgeFinset_le_of_maxDegree_eq_add_one`), exterior degree bound $d_G(u) \le b$
    on $V_2$ for $b \ge 11$ and $2b + 1 \le n \le 2b + 3$
    (`degree_le_b_of_mem_v2_of_maxDegree_eq_add_one`), high-degree vertex count and global
    degree-sum bound (`card_v1_degree_eq_add_one_le`,
    `two_mul_card_edgeFinset_le_of_v2_degree_le_b`), and near $b$-regular characterization
    (`clm_nneq`).
-/

public section

namespace Papers.arxiv_2604_15806

open SimpleGraph Finset

/-! ### 1. Combinatorial Helpers and Section-3 Neighborhood Decomposition -/

private lemma two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  rw [Nat.choose_two_right]
  cases x with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h := Nat.even_iff.mp (mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m)
    have hdiv : 2 * ((m + 1) * m / 2) = (m + 1) * m := by omega
    nlinarith only [hdiv]

private lemma mul_add_sub_mul {a n : ℕ} (h : a ≤ n) (c : ℕ) : a * c + (n - a) * c = n * c := by
  rw [← add_mul, Nat.add_sub_of_le h]

private lemma sum_le_card_mul {α : Type*} (s : Finset α) {f : α → ℕ} {c : ℕ}
    (h : ∀ x ∈ s, f x ≤ c) : ∑ x ∈ s, f x ≤ s.card * c :=
  (sum_le_sum h).trans (by simp)

private lemma sum_subset_add_sdiff {α : Type*} [DecidableEq α] {s t : Finset α} (hst : s ⊆ t)
    (f : α → ℕ) : ∑ x ∈ t, f x = (∑ x ∈ s, f x) + ∑ x ∈ t \ s, f x := by
  rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hst]

private lemma card_induce_le_choose_two {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : #(G.induce (S : Set V)).edgeFinset ≤ S.card.choose 2 := by
  classical
  calc #(G.induce (S : Set V)).edgeFinset
      ≤ #(⊤ : SimpleGraph (S : Set V)).edgeFinset :=
        card_le_card (edgeFinset_subset_edgeFinset.mpr le_top)
    _ = S.card.choose 2 := by rw [card_edgeFinset_top_eq_card_choose_two]; simp

private lemma card_induce_singleton_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∈ S) :
    #(G.induce (S : Set V)).edgeFinset =
      degreeOn G (S \ {u}) u + #(G.induce ((S \ {u} : Finset V) : Set V)).edgeFinset := by
  have hpart := card_edgeFinset_sdiff_partition G (singleton_subset_iff.mpr hu)
  have h0 := card_induce_le_choose_two G {u}
  rw [card_singleton] at h0
  rw [hpart, Nat.eq_zero_of_le_zero h0, zero_add, crossEdges_apply, sum_singleton]

private lemma sdiff_insert_eq_sdiff_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (u : V) : Finset.univ \ insert u U = (Finset.univ \ U) \ {u} := by
  ext z; simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
  exact and_comm

private lemma two_mul_induce_add_two_mul_cross_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * (#(G.induce (U : Set V)).edgeFinset + crossEdges G U (Finset.univ \ U)) =
      (∑ x ∈ U, G.degree x) + crossEdges G U (Finset.univ \ U) := by
  have h1 := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G U
  have h2 : (∑ x ∈ U, degreeOn G U x) + crossEdges G U (Finset.univ \ U) =
      ∑ x ∈ U, G.degree x := by
    rw [crossEdges_apply, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ degreeOn_add_degreeOn_sdiff G U x
  omega

private lemma choose_b_add_four_add_choose_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b q : ℕ}
    (hG : G.IsExtremal (doubleStar 3 b).Free) (hq : q ≤ b + 4)
    (hn : Fintype.card V = (b + 4) + q) :
    (b + 4).choose 2 + q.choose 2 ≤ #G.edgeFinset := by
  rw [card_edgeFinset_of_isExtremal_free hG]
  simpa using cliquePlusClique_le_extremalNumber_doubleStar (p := 1) (m := b + 4) (q := q)
    (a := 3) (b := b) (by omega) (by omega) (by omega)

private lemma degreeOn_compl_closed_le_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hfree : (doubleStar 3 b).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : 4 ≤ G.degree x) (hdy : b + 1 ≤ G.degree y) :
    degreeOn G (Finset.univ \ insert y (G.neighborFinset y)) x + G.degree y ≤ b + 3 := by
  set Ny : Finset V := insert y (G.neighborFinset y)
  let R : Finset V := G.neighborFinset x ∩ (Finset.univ \ Ny)
  have hle := card_union_neighborFinset_le_of_not_doubleStar hfree hxy hdx hdy
  have hsub : R ∪ Ny ⊆ G.neighborFinset x ∪ G.neighborFinset y := fun z hz ↦ by
    rcases mem_union.mp hz with hzR | hzNy
    · exact mem_union_left _ (mem_inter.mp hzR).1
    · rcases mem_insert.mp hzNy with rfl | hzN
      · exact mem_union_left _ ((G.mem_neighborFinset x z).mpr hxy)
      · exact mem_union_right _ hzN
  have hdisj : Disjoint R Ny :=
    disjoint_left.mpr fun z hzR hzNy ↦ (mem_sdiff.mp (mem_inter.mp hzR).2).2 hzNy
  have hcardNy : Ny.card = G.degree y + 1 := by
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self y), G.card_neighborFinset_eq_degree]
  have hcardR : R.card = degreeOn G (Finset.univ \ Ny) x := (degreeOn_apply G _ x).symm
  have hunion := card_union_of_disjoint hdisj ▸ card_le_card hsub
  omega

private lemma maxDegree_bounds_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free) :
    b ≤ G.maxDegree ∧ G.maxDegree ≤ b + 2 := by
  have hup := maxDegree_le_of_connected_of_isExtremal_doubleStar (a := 3) (by omega) hb
    (by omega) hconn hG
  exact ⟨lem_maxdegree_lower (a := 3) (by omega) hG, by omega⟩

private lemma card_closed_neighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    (insert v₀ (G.neighborFinset v₀)).card = G.degree v₀ + 1 := by
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self v₀), G.card_neighborFinset_eq_degree]

private lemma card_sdiff_closed_neighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    (Finset.univ \ insert v₀ (G.neighborFinset v₀)).card =
      Fintype.card V - (G.degree v₀ + 1) := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_closed_neighborhood]

private lemma crossEdges_v1_v2_eq_sum_s1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    crossEdges G (insert v₀ (G.neighborFinset v₀))
        (Finset.univ \ insert v₀ (G.neighborFinset v₀)) =
      ∑ v ∈ (G.neighborFinset v₀).filter
          (fun v ↦ 1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v),
        degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hsub : S₁ ⊆ V₁ := (filter_subset _ _).trans (subset_insert _ _)
  rw [crossEdges_apply, sum_subset_add_sdiff hsub]
  suffices ∑ x ∈ V₁ \ S₁, degreeOn G V₂ x = 0 by omega
  refine sum_eq_zero fun x hx ↦ ?_
  obtain ⟨hxV₁, hxS₁⟩ := mem_sdiff.mp hx
  rcases mem_insert.mp hxV₁ with hx0 | hxN
  · subst hx0; rw [degreeOn_apply, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun w hw ↦ (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_insert_of_mem (mem_inter.mp hw).1)
  · have hnot : ¬ (1 ≤ degreeOn G V₂ x) := fun h ↦ hxS₁ (mem_filter.mpr ⟨hxN, h⟩)
    omega

private lemma walk_exists_adj_sdiff {V : Type*} {G : SimpleGraph V} {U : Finset V} {x y : V}
    (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) : ∃ u ∈ U, ∃ w ∉ U, G.Adj u w := by
  classical
  induction p with
  | nil => exact absurd hx hy
  | @cons a b _ hab _ ih => exact if hb : b ∈ U then ih hb hy else ⟨a, hx, b, hb, hab⟩

private lemma card_boundaryNeighbors_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ : V}
    (hv₀ : G.degree v₀ = G.maxDegree) :
    1 ≤ ((G.neighborFinset v₀).filter fun v ↦
        1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card ∧
      ((G.neighborFinset v₀).filter fun v ↦
        1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card ≤
        G.maxDegree := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hΔ := maxDegree_bounds_of_connected hb hn hconn hG
  have hcardV₂ : V₂.card = Fintype.card V - (G.maxDegree + 1) := by
    rw [card_sdiff_closed_neighborhood, hv₀]
  obtain ⟨y, hyV₂⟩ := card_pos.mp (by omega : 0 < V₂.card)
  obtain ⟨u, huV₁, w, hwV₁, huw⟩ := walk_exists_adj_sdiff (hconn.preconnected v₀ y).some
    (mem_insert_self _ _) (mem_sdiff.mp hyV₂).2
  have huN : u ∈ G.neighborFinset v₀ := (mem_insert.mp huV₁).elim
    (fun h ↦ absurd (h ▸ mem_insert_of_mem ((G.mem_neighborFinset u w).mpr huw)) hwV₁) id
  have huS₁ : u ∈ S₁ := mem_filter.mpr ⟨huN, by
    rw [degreeOn_apply]
    exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw,
      mem_sdiff.mpr ⟨mem_univ w, hwV₁⟩⟩⟩⟩
  exact ⟨card_pos.mpr ⟨u, huS₁⟩, (card_le_card (filter_subset _ _)).trans
    (by rw [G.card_neighborFinset_eq_degree, hv₀])⟩

private lemma degreeOn_v2_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hfree : (doubleStar 3 b).Free G)
    {v₀ v : V} (hv₀ : b + 1 ≤ G.degree v₀) (hv : v ∈ G.neighborFinset v₀) :
    degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v ≤ 2 := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  have hadj : G.Adj v v₀ := ((G.mem_neighborFinset v₀ v).mp hv).symm
  have hdegV₁ : 1 ≤ degreeOn G V₁ v := by
    rw [degreeOn_apply]
    exact card_pos.mpr ⟨v₀, mem_inter.mpr ⟨(G.mem_neighborFinset v v₀).mpr hadj,
      mem_insert_self _ _⟩⟩
  have hsum : degreeOn G V₁ v + degreeOn G V₂ v = G.degree v := degreeOn_add_degreeOn_sdiff G V₁ v
  by_contra hgt
  have hbound : degreeOn G V₂ v + G.degree v₀ ≤ b + 3 :=
    degreeOn_compl_closed_le_of_adj hfree hadj (by omega) hv₀
  omega

private lemma crossEdges_v1_v2_le_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hfree : (doubleStar 3 b).Free G)
    {v₀ : V} (hv₀ : b + 1 ≤ G.degree v₀) :
    crossEdges G (insert v₀ (G.neighborFinset v₀))
        (Finset.univ \ insert v₀ (G.neighborFinset v₀)) ≤
      2 * ((G.neighborFinset v₀).filter fun v ↦
        1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card := by
  rw [crossEdges_v1_v2_eq_sum_s1 G v₀, mul_comm]
  exact sum_le_card_mul _ fun v hv ↦ degreeOn_v2_le_two hfree hv₀ (mem_filter.mp hv).1

/-! ### 2. Boundary-Neighbor Degree Bound (`clm_dvi`) -/

private lemma degreeOn_v1_eq_one_of_degreeOn_v2_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hfree : (doubleStar 3 b).Free G)
    {v₀ v : V} (hv₀ : G.degree v₀ = b + 2) (hv : v ∈ G.neighborFinset v₀)
    (hv2 : degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v = 2) :
    degreeOn G (insert v₀ (G.neighborFinset v₀)) v = 1 := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  have hadj : G.Adj v v₀ := ((G.mem_neighborFinset v₀ v).mp hv).symm
  have hge : 1 ≤ degreeOn G V₁ v := by
    rw [degreeOn_apply]
    exact card_pos.mpr ⟨v₀, mem_inter.mpr ⟨(G.mem_neighborFinset v v₀).mpr hadj,
      mem_insert_self _ _⟩⟩
  have hsum : degreeOn G V₁ v + degreeOn G V₂ v = G.degree v := degreeOn_add_degreeOn_sdiff G V₁ v
  by_contra hne
  have hbound : degreeOn G V₂ v + G.degree v₀ ≤ b + 3 :=
    degreeOn_compl_closed_le_of_adj hfree hadj (by omega) (by omega)
  omega

private lemma degreeOn_v2_sdiff_le_two_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hfree : (doubleStar 3 b).Free G)
    {v₀ v u : V} {S : Finset V} (hv : v ∈ G.neighborFinset v₀) (huv : G.Adj u v)
    (hdv : b + 1 ≤ G.degree v)
    (hsubS : G.neighborFinset v ∩ (Finset.univ \ insert v₀ (G.neighborFinset v₀)) ⊆ S) :
    degreeOn G ((Finset.univ \ insert v₀ (G.neighborFinset v₀)) \ S) u ≤ 2 := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set Nv : Finset V := insert v (G.neighborFinset v)
  have hvV₁ : v ∈ V₁ := mem_insert_of_mem hv
  have hvR : v ∉ V₂ \ S := fun h ↦ (mem_sdiff.mp ((mem_sdiff.mp h).1)).2 hvV₁
  have hdeg_add : 1 ≤ degreeOn G (Finset.univ \ (V₂ \ S)) u := by
    rw [degreeOn_apply]
    exact card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
      mem_sdiff.mpr ⟨mem_univ v, hvR⟩⟩⟩
  have hsum := degreeOn_add_degreeOn_sdiff G (V₂ \ S) u
  have hdisjNv : V₂ \ S ⊆ Finset.univ \ Nv := fun z hz ↦ by
    obtain ⟨hzV₂, hzS⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨mem_univ z, fun hzNv ↦ ?_⟩
    rcases mem_insert.mp hzNv with rfl | hzN
    · exact (mem_sdiff.mp hzV₂).2 hvV₁
    · exact hzS (hsubS (mem_inter.mpr ⟨hzN, hzV₂⟩))
  have hmono : degreeOn G (V₂ \ S) u ≤ degreeOn G (Finset.univ \ Nv) u := by
    rw [degreeOn_apply, degreeOn_apply]; exact card_le_card (inter_subset_inter_left hdisjNv)
  by_contra hgt
  have hbound : degreeOn G (Finset.univ \ Nv) u + G.degree v ≤ b + 3 :=
    degreeOn_compl_closed_le_of_adj hfree huv (by omega) hdv
  omega

private lemma clm_dvi_case_add_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b)
    (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ v : V}
    (hv₀ : G.degree v₀ = G.maxDegree) (hΔ : G.maxDegree = b + 2)
    (hv : v ∈ G.neighborFinset v₀)
    (hvV₂ : 1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v) :
    G.degree v ≤ b := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun w ↦ 1 ≤ degreeOn G V₂ w
  by_contra hlt
  have hdv : b + 1 ≤ G.degree v := by omega
  obtain ⟨u₁, hu₁⟩ := card_pos.mp ((degreeOn_apply G V₂ v) ▸ hvV₂)
  obtain ⟨hvu₁, hu₁V₂⟩ := mem_inter.mp hu₁
  have hu₁v : G.Adj u₁ v := ((G.mem_neighborFinset v u₁).mp hvu₁).symm
  have htv_le : degreeOn G V₂ v ≤ 2 := degreeOn_v2_le_two hG.1 (by omega) hv
  have hu₁_deg : degreeOn G (V₂ \ {u₁}) u₁ ≤ 3 := by
    set Nv : Finset V := insert v (G.neighborFinset v)
    have hvV₁ : v ∈ V₁ := mem_insert_of_mem hv
    have hv_not : v ∉ V₂ \ {u₁} := fun h ↦ (mem_sdiff.mp ((mem_sdiff.mp h).1)).2 hvV₁
    have hdeg_v : 1 ≤ degreeOn G (Finset.univ \ (V₂ \ {u₁})) u₁ := by
      rw [degreeOn_apply]
      exact card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset u₁ v).mpr hu₁v,
        mem_sdiff.mpr ⟨mem_univ v, hv_not⟩⟩⟩
    have hsum_u₁ := degreeOn_add_degreeOn_sdiff G (V₂ \ {u₁}) u₁
    let Wv : Finset V := (V₂ \ {u₁}) ∩ Nv
    have hWv_sub : Wv ⊆ (G.neighborFinset v ∩ V₂).erase u₁ := fun z hz ↦ by
      obtain ⟨hzR, hzNv⟩ := mem_inter.mp hz
      obtain ⟨hzV₂, hzu₁⟩ := mem_sdiff.mp hzR
      rcases mem_insert.mp hzNv with hzv | hzN
      · rw [hzv] at hzV₂; exact absurd hvV₁ (mem_sdiff.mp hzV₂).2
      · exact mem_erase.mpr ⟨mem_singleton.not.mp hzu₁, mem_inter.mpr ⟨hzN, hzV₂⟩⟩
    have hWv_le : Wv.card ≤ 1 := by
      have h1 := card_le_card hWv_sub
      rw [card_erase_of_mem hu₁, ← degreeOn_apply G V₂ v] at h1; omega
    have hsplit : degreeOn G (V₂ \ {u₁}) u₁ =
        degreeOn G Wv u₁ + degreeOn G ((V₂ \ {u₁}) \ Wv) u₁ :=
      (degreeOn_add_degreeOn_sdiff_of_subset G inter_subset_left u₁).symm
    have hdegWv : degreeOn G Wv u₁ ≤ 1 := (degreeOn_le_card G Wv u₁).trans hWv_le
    have hsub_compl : (V₂ \ {u₁}) \ Wv ⊆ Finset.univ \ Nv := fun z hz ↦
      mem_sdiff.mpr ⟨mem_univ z, fun hzNv ↦ (mem_sdiff.mp hz).2
        (mem_inter.mpr ⟨(mem_sdiff.mp hz).1, hzNv⟩)⟩
    have hmono : degreeOn G ((V₂ \ {u₁}) \ Wv) u₁ ≤ degreeOn G (Finset.univ \ Nv) u₁ := by
      rw [degreeOn_apply, degreeOn_apply]; exact card_le_card (inter_subset_inter_left hsub_compl)
    by_contra hgt
    have hbound : degreeOn G (Finset.univ \ Nv) u₁ + G.degree v ≤ b + 3 :=
      degreeOn_compl_closed_le_of_adj hG.1 hu₁v (by omega) hdv
    omega
  set L : Finset V := S₁.filter fun w ↦ degreeOn G V₂ w = 1
  have hLS₁ : L ⊆ S₁ := filter_subset _ _
  have hS₁V₁ : S₁ ⊆ V₁ := (filter_subset _ _).trans (subset_insert _ _)
  have hcardV₁ : V₁.card = b + 3 := by rw [card_closed_neighborhood, hv₀, hΔ]
  have hs_le : S₁.card ≤ b + 2 := (card_le_card (filter_subset _ _)).trans
    (by rw [G.card_neighborFinset_eq_degree, hv₀, hΔ])
  have hℓ_le : L.card ≤ S₁.card := card_le_card hLS₁
  have hS₁_two : ∀ w ∈ S₁ \ L, degreeOn G V₂ w = 2 := fun w hw ↦ by
    obtain ⟨hwS₁, hwL⟩ := mem_sdiff.mp hw
    obtain ⟨hwN, hw1⟩ := mem_filter.mp hwS₁
    have hwle : degreeOn G V₂ w ≤ 2 := degreeOn_v2_le_two hG.1 (by omega) hwN
    have hwne : degreeOn G V₂ w ≠ 1 := fun h1 ↦ hwL (mem_filter.mpr ⟨hwS₁, h1⟩)
    omega
  have hsum_L : ∑ w ∈ L, degreeOn G V₁ w ≤ L.card * (b + 1) :=
    sum_le_card_mul L fun w hw ↦ by
      have hw1 : degreeOn G V₂ w = 1 := (mem_filter.mp hw).2
      have htot : degreeOn G V₁ w + degreeOn G V₂ w = G.degree w :=
        degreeOn_add_degreeOn_sdiff G V₁ w
      have hmax := G.degree_le_maxDegree w
      omega
  have hsum_S₁L : ∑ w ∈ S₁ \ L, degreeOn G V₁ w ≤ S₁.card - L.card := by
    have h1 := sum_le_card_mul (S₁ \ L) fun w hw ↦
      (degreeOn_v1_eq_one_of_degreeOn_v2_eq_two hG.1 (hv₀.trans hΔ)
        (mem_filter.mp (mem_sdiff.mp hw).1).1 (hS₁_two w hw)).le
    rw [card_sdiff_of_subset hLS₁, mul_one] at h1; exact h1
  have hsum_V₁S₁ : ∑ w ∈ V₁ \ S₁, degreeOn G V₁ w ≤ (b + 3 - S₁.card) * (b + 2) := by
    have h1 := sum_le_card_mul (V₁ \ S₁) fun w _ ↦
      (degreeOn_le_degree G V₁ w).trans ((G.degree_le_maxDegree w).trans hΔ.le)
    rw [card_sdiff_of_subset hS₁V₁, hcardV₁] at h1; exact h1
  have h2V₁ : 2 * #(G.induce (V₁ : Set V)).edgeFinset ≤
      L.card * (b + 1) + (S₁.card - L.card) + (b + 3 - S₁.card) * (b + 2) := by
    rw [two_mul_card_edgeFinset_induce_eq_sum_degreeOn, sum_subset_add_sdiff hS₁V₁,
      sum_subset_add_sdiff hLS₁]; omega
  have hcross : crossEdges G V₁ V₂ = L.card + 2 * (S₁.card - L.card) := by
    have hcs : crossEdges G V₁ V₂ = ∑ w ∈ S₁, degreeOn G V₂ w := crossEdges_v1_v2_eq_sum_s1 G v₀
    rw [hcs, sum_subset_add_sdiff hLS₁]
    have hc1 : ∑ w ∈ L, degreeOn G V₂ w = L.card := by
      rw [sum_congr rfl fun w hw ↦ (mem_filter.mp hw).2, sum_const, smul_eq_mul, mul_one]
    have hc2 : ∑ w ∈ S₁ \ L, degreeOn G V₂ w = (S₁.card - L.card) * 2 := by
      rw [sum_congr rfl hS₁_two, sum_const, smul_eq_mul, card_sdiff_of_subset hLS₁]
    omega
  let VS : Finset V := insert u₁ V₁
  have hcardVS : VS.card = b + 4 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hu₁V₂).2, hcardV₁]
  have hV₂_part := card_induce_singleton_split G hu₁V₂
  have hpart : #G.edgeFinset = #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ +
      #(G.induce (V₂ : Set V)).edgeFinset := card_edgeFinset_eq_partition G V₁
  have hsurg := card_edgeFinset_le_choose_add_induce_sdiff hG VS (by omega)
  rw [hcardVS, sdiff_insert_eq_sdiff_singleton V₁ u₁] at hsurg
  have hchoose := two_mul_choose_two_add (b + 4)
  have halg1 : L.card * (b + 3) + (S₁.card - L.card) * 5 ≤ S₁.card * (b + 3) := by
    have h5 := Nat.mul_le_mul_left (S₁.card - L.card) (by omega : 5 ≤ b + 3)
    have hadd := mul_add_sub_mul hℓ_le (b + 3)
    omega
  have hmul := mul_add_sub_mul (by omega : S₁.card ≤ b + 3) (b + 2)
  nlinarith only [hb, hs_le, hℓ_le, hu₁_deg, h2V₁, hcross, hV₂_part, hpart, hsurg, hchoose,
    halg1, hmul]

private lemma clm_dvi_case_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b)
    (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ v : V}
    (hv₀ : G.degree v₀ = G.maxDegree) (hΔ : G.maxDegree = b + 1)
    (hv : v ∈ G.neighborFinset v₀)
    (hvV₂ : 1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v) :
    G.degree v ≤ b := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun w ↦ 1 ≤ degreeOn G V₂ w
  by_contra hlt
  have hdv : b + 1 ≤ G.degree v := by omega
  obtain ⟨u₁, hu₁⟩ := card_pos.mp ((degreeOn_apply G V₂ v) ▸ hvV₂)
  obtain ⟨hvu₁, hu₁V₂⟩ := mem_inter.mp hu₁
  have hu₁v : G.Adj u₁ v := ((G.mem_neighborFinset v u₁).mp hvu₁).symm
  have hcardV₁ : V₁.card = b + 2 := by rw [card_closed_neighborhood, hv₀, hΔ]
  have hs_le : S₁.card ≤ b + 1 := (card_le_card (filter_subset _ _)).trans
    (by rw [G.card_neighborFinset_eq_degree, hv₀, hΔ])
  have hsum_degV₁ : ∑ x ∈ V₁, G.degree x ≤ (b + 2) * (b + 1) := by
    have h1 := sum_le_card_mul V₁ fun x _ ↦ (G.degree_le_maxDegree x).trans hΔ.le
    rw [hcardV₁] at h1; exact h1
  have h2V₁_cross : 2 * (#(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂) ≤
      (b + 2) * (b + 1) + crossEdges G V₁ V₂ := by
    have hid : 2 * (#(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂) =
        (∑ x ∈ V₁, G.degree x) + crossEdges G V₁ V₂ := two_mul_induce_add_two_mul_cross_eq G V₁
    omega
  have hpart : #G.edgeFinset = #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ +
      #(G.induce (V₂ : Set V)).edgeFinset := card_edgeFinset_eq_partition G V₁
  by_cases hall1 : ∀ w ∈ S₁, degreeOn G V₂ w = 1
  · have htv1 : degreeOn G V₂ v = 1 := hall1 v (mem_filter.mpr ⟨hv, hvV₂⟩)
    have hcross_le : crossEdges G V₁ V₂ ≤ b + 1 := by
      have hcs : crossEdges G V₁ V₂ = ∑ w ∈ S₁, degreeOn G V₂ w := crossEdges_v1_v2_eq_sum_s1 G v₀
      rw [hcs, sum_congr rfl hall1, sum_const, smul_eq_mul, mul_one]; exact hs_le
    have hNv_eq : G.neighborFinset v ∩ V₂ = {u₁} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu₁)
        (by rw [card_singleton, ← degreeOn_apply G V₂ v, htv1])).symm
    have hu₁_deg : degreeOn G (V₂ \ {u₁}) u₁ ≤ 2 :=
      degreeOn_v2_sdiff_le_two_of_subset hG.1 hv hu₁v hdv hNv_eq.le
    let VS : Finset V := insert u₁ V₁
    have hcardVS : VS.card = b + 3 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hu₁V₂).2, hcardV₁]
    have hV₂_part := card_induce_singleton_split G hu₁V₂
    have hsurg := card_edgeFinset_le_choose_add_induce_sdiff hG VS (by omega)
    rw [hcardVS, sdiff_insert_eq_sdiff_singleton V₁ u₁] at hsurg
    have hchoose := two_mul_choose_two_add (b + 3)
    nlinarith only [hb, hpart, hV₂_part, h2V₁_cross, hcross_le, hu₁_deg, hsurg, hchoose]
  · push Not at hall1
    obtain ⟨wk, hwkS₁, hwk_ne1⟩ := hall1
    obtain ⟨hwkN, hwk1⟩ := mem_filter.mp hwkS₁
    have hwk_le2 : degreeOn G V₂ wk ≤ 2 := degreeOn_v2_le_two hG.1 (by omega) hwkN
    have hwk2 : degreeOn G V₂ wk = 2 := by omega
    have hcross_le : crossEdges G V₁ V₂ ≤ 2 * (b + 1) := by
      have hc2 : crossEdges G V₁ V₂ ≤ 2 * S₁.card :=
        crossEdges_v1_v2_le_two_mul hG.1 (by omega)
      omega
    have hexS : ∃ S : Finset V, S ⊆ V₂ ∧ S.card = 2 ∧
        #(G.induce (S : Set V)).edgeFinset + crossEdges G S (V₂ \ S) ≤ b + 3 := by
      have htv_le2 : degreeOn G V₂ v ≤ 2 := degreeOn_v2_le_two hG.1 (by omega) hv
      by_cases htv2 : degreeOn G V₂ v = 2
      · let S : Finset V := G.neighborFinset v ∩ V₂
        have hS_card : S.card = 2 := by rw [← degreeOn_apply G V₂ v, htv2]
        have hindS : #(G.induce (S : Set V)).edgeFinset ≤ 1 := by
          have h0 := card_induce_le_choose_two G S; rw [hS_card] at h0; exact h0
        have hcrossS : crossEdges G S (V₂ \ S) ≤ 4 := by
          rw [crossEdges_apply]
          have h1 := sum_le_card_mul S fun u hu ↦
            degreeOn_v2_sdiff_le_two_of_subset hG.1 hv
              (((G.mem_neighborFinset v u).mp (mem_inter.mp hu).1).symm) hdv Subset.rfl
          rw [hS_card] at h1; exact h1
        exact ⟨S, inter_subset_right, hS_card, by omega⟩
      · have htv1 : degreeOn G V₂ v = 1 := by omega
        have hcard_erase : 1 ≤ ((G.neighborFinset wk ∩ V₂).erase u₁).card := by
          by_cases hmem : u₁ ∈ G.neighborFinset wk ∩ V₂
          · rw [card_erase_of_mem hmem, ← degreeOn_apply G V₂ wk, hwk2]
          · rw [erase_eq_of_notMem hmem, ← degreeOn_apply G V₂ wk, hwk2]; omega
        obtain ⟨uk, huk_er⟩ := card_pos.mp hcard_erase
        obtain ⟨huk_ne, huk_int⟩ := mem_erase.mp huk_er
        obtain ⟨hwkuk, hukV₂⟩ := mem_inter.mp huk_int
        let S : Finset V := {u₁, uk}
        have hS_sub : S ⊆ V₂ := fun z hz ↦ (mem_insert.mp hz).elim
          (fun h ↦ h ▸ hu₁V₂) (fun h ↦ mem_singleton.mp h ▸ hukV₂)
        have hS_card : S.card = 2 := card_pair huk_ne.symm
        have hindS : #(G.induce (S : Set V)).edgeFinset ≤ 1 := by
          have h0 := card_induce_le_choose_two G S; rw [hS_card] at h0; exact h0
        have hNv_eq : G.neighborFinset v ∩ V₂ = {u₁} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu₁)
            (by rw [card_singleton, ← degreeOn_apply G V₂ v, htv1])).symm
        have hu₁_deg : degreeOn G (V₂ \ S) u₁ ≤ 2 :=
          degreeOn_v2_sdiff_le_two_of_subset hG.1 hv hu₁v hdv
            (hNv_eq.le.trans (singleton_subset_iff.mpr (mem_insert_self u₁ {uk})))
        have huk_deg : degreeOn G (V₂ \ S) uk ≤ b := by
          have hwk_not : wk ∉ V₂ \ S := fun h ↦
            (mem_sdiff.mp ((mem_sdiff.mp h).1)).2 (mem_insert_of_mem hwkN)
          have hdeg_wk : 1 ≤ degreeOn G (Finset.univ \ (V₂ \ S)) uk := by
            rw [degreeOn_apply]
            exact card_pos.mpr ⟨wk, mem_inter.mpr ⟨(G.mem_neighborFinset uk wk).mpr
              (((G.mem_neighborFinset wk uk).mp hwkuk).symm),
              mem_sdiff.mpr ⟨mem_univ wk, hwk_not⟩⟩⟩
          have hsum_uk := degreeOn_add_degreeOn_sdiff G (V₂ \ S) uk
          have hmax_uk := (G.degree_le_maxDegree uk).trans hΔ.le
          omega
        have hcrossS : crossEdges G S (V₂ \ S) ≤ 2 + b := by
          rw [crossEdges_apply, sum_pair huk_ne.symm]; omega
        exact ⟨S, hS_sub, hS_card, by omega⟩
    obtain ⟨S, hS_sub, hS_card, hS_bound⟩ := hexS
    let VS : Finset V := V₁ ∪ S
    have hdisj_V₁S : Disjoint V₁ S :=
      disjoint_left.mpr fun z hzV₁ hzS ↦ (mem_sdiff.mp (hS_sub hzS)).2 hzV₁
    have hcardVS : VS.card = b + 4 := by
      rw [card_union_of_disjoint hdisj_V₁S, hcardV₁, hS_card]
    have hsdiff_eq : Finset.univ \ VS = V₂ \ S := by ext z; simp [VS, V₂, mem_sdiff]
    have hV₂_part := card_edgeFinset_sdiff_partition G hS_sub
    have hsurg := card_edgeFinset_le_choose_add_induce_sdiff hG VS (by omega)
    rw [hcardVS, hsdiff_eq] at hsurg
    have hchoose := two_mul_choose_two_add (b + 4)
    nlinarith only [hb, hpart, hV₂_part, h2V₁_cross, hcross_le, hS_bound, hsurg, hchoose]

/-- Every neighbor `v` of a maximum-degree vertex `v₀` that sends at least one edge outside
`insert v₀ (G.neighborFinset v₀)` has degree at most `b` whenever `G.maxDegree` is `b + 1` or
`b + 2`. -/
theorem clm_dvi {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free)
    {v₀ v : V} (hv₀ : G.degree v₀ = G.maxDegree)
    (hΔ : G.maxDegree = b + 1 ∨ G.maxDegree = b + 2)
    (hv : v ∈ G.neighborFinset v₀)
    (hvV₂ : 1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v) :
    G.degree v ≤ b := by
  have _ := maxDegree_bounds_of_connected hb hn hconn hG
  exact hΔ.elim (fun h1 ↦ clm_dvi_case_add_one hb hG hv₀ h1 hv hvV₂)
    (fun h2 ↦ clm_dvi_case_add_two hb hG hv₀ h2 hv hvV₂)

/-! ### 3. Edge-Count Bounds and Exclusion of Maximum Degree `b + 2` -/

/-- When `G.maxDegree = b + 2` and `v₀` attains `G.maxDegree`, the internal plus crossing edge
count on `insert v₀ (G.neighborFinset v₀)` is at most `(b + 3).choose 2`. -/
theorem card_edgeFinset_v1_add_cross_le_of_maxDegree_eq_add_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b)
    (hn : b + 5 ≤ Fintype.card V) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ : V} (hv₀ : G.degree v₀ = G.maxDegree)
    (hΔ : G.maxDegree = b + 2) :
    #(G.induce ((insert v₀ (G.neighborFinset v₀) : Finset V) : Set V)).edgeFinset +
        crossEdges G (insert v₀ (G.neighborFinset v₀))
          (Finset.univ \ insert v₀ (G.neighborFinset v₀)) ≤
      (b + 3).choose 2 ∧
      #G.edgeFinset ≤
        (b + 3).choose 2 +
          #(G.induce
            ((Finset.univ \ insert v₀ (G.neighborFinset v₀) : Finset V) : Set V)).edgeFinset := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hS₁V₁ : S₁ ⊆ V₁ := (filter_subset _ _).trans (subset_insert _ _)
  have hcardV₁ : V₁.card = b + 3 := by rw [card_closed_neighborhood, hv₀, hΔ]
  have hs_bounds : 1 ≤ S₁.card ∧ S₁.card ≤ G.maxDegree :=
    card_boundaryNeighbors_bounds hb hn hconn hG hv₀
  have hsumS₁ : ∑ v ∈ S₁, G.degree v ≤ S₁.card * b :=
    sum_le_card_mul S₁ fun v hv ↦
      clm_dvi hb hn hconn hG hv₀ (Or.inr hΔ) (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hsum_rest : ∑ v ∈ V₁ \ S₁, G.degree v ≤ (b + 3 - S₁.card) * (b + 2) := by
    have h1 := sum_le_card_mul (V₁ \ S₁) fun v _ ↦ (G.degree_le_maxDegree v).trans hΔ.le
    rw [card_sdiff_of_subset hS₁V₁, hcardV₁] at h1; exact h1
  have hsumV₁ : (∑ x ∈ V₁, G.degree x) + 2 * S₁.card ≤ (b + 3) * (b + 2) := by
    rw [sum_subset_add_sdiff hS₁V₁]
    have hmul := mul_add_sub_mul (by omega : S₁.card ≤ b + 3) (b + 2)
    nlinarith only [hsumS₁, hsum_rest, hmul]
  have hcross_le : crossEdges G V₁ V₂ ≤ 2 * S₁.card :=
    crossEdges_v1_v2_le_two_mul hG.1 (by omega)
  have hid : 2 * (#(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂) =
      (∑ x ∈ V₁, G.degree x) + crossEdges G V₁ V₂ := two_mul_induce_add_two_mul_cross_eq G V₁
  have hchoose := two_mul_choose_two_add (b + 3)
  have h1 : #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ ≤ (b + 3).choose 2 := by
    nlinarith only [hsumV₁, hcross_le, hid, hchoose]
  have hpart : #G.edgeFinset = #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ +
      #(G.induce (V₂ : Set V)).edgeFinset := card_edgeFinset_eq_partition G V₁
  exact ⟨h1, by omega⟩

/-- Every connected `(doubleStar 3 b)`-free extremal graph on `b + 5 ≤ n < 2 * (b + 4)` vertices
with `3 < b` has maximum degree at most `b + 1`. -/
theorem maxDegree_le_add_one_of_lt_two_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hlt : Fintype.card V < 2 * (b + 4)) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) :
    G.maxDegree ≤ b + 1 := by
  classical
  have hΔ := maxDegree_bounds_of_connected hb hn hconn hG
  by_contra hgt
  have hΔ2 : G.maxDegree = b + 2 := by omega
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hv₀_eq : G.degree v₀ = G.maxDegree := hv₀.symm
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  let q : ℕ := Fintype.card V - (b + 4)
  have hq1 : 1 ≤ q := by omega
  have hcardV₂ : V₂.card = q + 1 := by rw [card_sdiff_closed_neighborhood, hv₀_eq, hΔ2]; omega
  have hlow := choose_b_add_four_add_choose_le hG (q := q) (by omega) (by omega)
  have hv1 : #G.edgeFinset ≤ (b + 3).choose 2 + #(G.induce (V₂ : Set V)).edgeFinset :=
    (card_edgeFinset_v1_add_cross_le_of_maxDegree_eq_add_two hb hn hconn hG hv₀_eq hΔ2).2
  have hch4 := two_mul_choose_two_add (b + 4)
  have hch3 := two_mul_choose_two_add (b + 3)
  have hchq := two_mul_choose_two_add q
  by_cases hq_lt : q ≤ b + 2
  · have hV₂_le : #(G.induce (V₂ : Set V)).edgeFinset ≤ (q + 1).choose 2 :=
      hcardV₂ ▸ card_induce_le_choose_two G V₂
    have hchq1 := two_mul_choose_two_add (q + 1)
    nlinarith only [hb, hq1, hq_lt, hlow, hv1, hV₂_le, hch4, hch3, hchq, hchq1]
  · have hq_eq : q = b + 3 := by omega
    have h2V₂ : 2 * #(G.induce (V₂ : Set V)).edgeFinset ≤ (q + 1) * (b + 2) := by
      rw [two_mul_card_edgeFinset_induce_eq_sum_degreeOn]
      have h1 := sum_le_card_mul V₂ fun u _ ↦
        (degreeOn_le_degree G V₂ u).trans ((G.degree_le_maxDegree u).trans hΔ2.le)
      rw [hcardV₂] at h1; exact h1
    nlinarith only [hb, hq_eq, hlow, hv1, h2V₂, hch4, hch3, hchq]

/-! ### 4. Maximum Degree `b + 1` Bounds and Claim `clm_nneq` -/

private lemma two_mul_v1_add_cross_add_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b)
    (hn : b + 5 ≤ Fintype.card V) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ : V} (hv₀ : G.degree v₀ = G.maxDegree)
    (hΔ : G.maxDegree = b + 1) :
    2 * (#(G.induce ((insert v₀ (G.neighborFinset v₀) : Finset V) : Set V)).edgeFinset +
        crossEdges G (insert v₀ (G.neighborFinset v₀))
          (Finset.univ \ insert v₀ (G.neighborFinset v₀))) +
      ((G.neighborFinset v₀).filter fun v ↦
        1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card ≤
      (b + 2) * (b + 1) +
        crossEdges G (insert v₀ (G.neighborFinset v₀))
          (Finset.univ \ insert v₀ (G.neighborFinset v₀)) := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hS₁V₁ : S₁ ⊆ V₁ := (filter_subset _ _).trans (subset_insert _ _)
  have hcardV₁ : V₁.card = b + 2 := by rw [card_closed_neighborhood, hv₀, hΔ]
  have hs_le : S₁.card ≤ b + 1 := (card_boundaryNeighbors_bounds hb hn hconn hG hv₀).2.trans hΔ.le
  have hsumS₁ : ∑ v ∈ S₁, G.degree v ≤ S₁.card * b :=
    sum_le_card_mul S₁ fun v hv ↦
      clm_dvi hb hn hconn hG hv₀ (Or.inl hΔ) (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hsum_rest : ∑ v ∈ V₁ \ S₁, G.degree v ≤ (b + 2 - S₁.card) * (b + 1) := by
    have h1 := sum_le_card_mul (V₁ \ S₁) fun v _ ↦ (G.degree_le_maxDegree v).trans hΔ.le
    rw [card_sdiff_of_subset hS₁V₁, hcardV₁] at h1; exact h1
  have hsumV₁ : (∑ x ∈ V₁, G.degree x) + S₁.card ≤ (b + 2) * (b + 1) := by
    rw [sum_subset_add_sdiff hS₁V₁]
    have hmul := mul_add_sub_mul (by omega : S₁.card ≤ b + 2) (b + 1)
    nlinarith only [hsumS₁, hsum_rest, hmul]
  have hid : 2 * (#(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂) =
      (∑ x ∈ V₁, G.degree x) + crossEdges G V₁ V₂ := two_mul_induce_add_two_mul_cross_eq G V₁
  omega

/-- When `G.maxDegree = b + 1` and `v₀` attains `G.maxDegree`, the internal plus crossing edge
count on `V₁ = insert v₀ (G.neighborFinset v₀)` is at most `((b + 2) * (b + 1) + s) / 2`, and the
total edge count is at most `((b + 2) * (b + 1) + s) / 2 + |V \ V₁|.choose 2`, where `s` is the
number of boundary neighbors of `v₀`. -/
theorem two_mul_card_edgeFinset_le_of_maxDegree_eq_add_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b)
    (hn : b + 5 ≤ Fintype.card V) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ : V} (hv₀ : G.degree v₀ = G.maxDegree)
    (hΔ : G.maxDegree = b + 1) :
    #(G.induce ((insert v₀ (G.neighborFinset v₀) : Finset V) : Set V)).edgeFinset +
        crossEdges G (insert v₀ (G.neighborFinset v₀))
          (Finset.univ \ insert v₀ (G.neighborFinset v₀)) ≤
      ((b + 2) * (b + 1) +
        ((G.neighborFinset v₀).filter fun v ↦
          1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card) / 2 ∧
      #G.edgeFinset ≤
        ((b + 2) * (b + 1) +
          ((G.neighborFinset v₀).filter fun v ↦
            1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card) / 2 +
          (Finset.univ \ insert v₀ (G.neighborFinset v₀)).card.choose 2 := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hbase : 2 * (#(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂) + S₁.card ≤
      (b + 2) * (b + 1) + crossEdges G V₁ V₂ :=
    two_mul_v1_add_cross_add_card_le hb hn hconn hG hv₀ hΔ
  have hcross_le : crossEdges G V₁ V₂ ≤ 2 * S₁.card :=
    crossEdges_v1_v2_le_two_mul hG.1 (by omega)
  have h1 : #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ ≤
      ((b + 2) * (b + 1) + S₁.card) / 2 := by omega
  have hpart : #G.edgeFinset = #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ +
      #(G.induce (V₂ : Set V)).edgeFinset := card_edgeFinset_eq_partition G V₁
  have hV₂ := card_induce_le_choose_two G V₂
  exact ⟨h1, by omega⟩

/-- For `11 ≤ b` and `2 * b + 1 ≤ Fintype.card V ≤ 2 * b + 3`, if `G` is a connected
`(doubleStar 3 b)`-free extremal graph with `G.maxDegree = b + 1` attained at `v₀`, then every
vertex `u` outside `insert v₀ (G.neighborFinset v₀)` has degree at most `b`. -/
theorem degree_le_b_of_mem_v2_of_maxDegree_eq_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 11 ≤ b)
    (hn_low : 2 * b + 1 ≤ Fintype.card V) (hn_high : Fintype.card V ≤ 2 * b + 3)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ u : V}
    (hv₀ : G.degree v₀ = G.maxDegree) (hΔ : G.maxDegree = b + 1)
    (hu : u ∈ Finset.univ \ insert v₀ (G.neighborFinset v₀)) :
    G.degree u ≤ b := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  let q : ℕ := Fintype.card V - (b + 4)
  have hq_le : q + 1 ≤ b := by omega
  have hcardV₁ : V₁.card = b + 2 := by rw [card_closed_neighborhood, hv₀, hΔ]
  have hcardV₂ : V₂.card = q + 2 := by rw [card_sdiff_closed_neighborhood, hv₀, hΔ]; omega
  by_cases huV₁ : degreeOn G V₁ u = 0
  · have hsum : degreeOn G V₁ u + degreeOn G V₂ u = G.degree u :=
      degreeOn_add_degreeOn_sdiff G V₁ u
    have hnot := degreeOn_not_mem_le G hu
    omega
  · have hmax_u := (G.degree_le_maxDegree u).trans hΔ.le
    by_contra hgt
    have hdu : G.degree u = b + 1 := by omega
    set r : ℕ := degreeOn G V₂ u
    have hr_sum : degreeOn G V₁ u + r = b + 1 := by
      have hsum : degreeOn G V₁ u + r = G.degree u := degreeOn_add_degreeOn_sdiff G V₁ u
      omega
    have hr_le_q1 : r ≤ q + 1 := by
      have hnot : r ≤ V₂.card - 1 := degreeOn_not_mem_le G hu; omega
    have hlow := choose_b_add_four_add_choose_le hG (q := q) (by omega) (by omega)
    have hch4 := two_mul_choose_two_add (b + 4)
    have hchq := two_mul_choose_two_add q
    have h2V₂_r : 2 * #(G.induce (V₂ : Set V)).edgeFinset ≤ q * (q + 1) + 2 * r := by
      have hpart_u := card_induce_singleton_split G hu
      have hdeg_self : degreeOn G {u} u = 0 := by
        have h0 := degreeOn_not_mem_le G (mem_singleton_self u); rw [card_singleton] at h0; omega
      have hadd : degreeOn G {u} u + degreeOn G (V₂ \ {u}) u = r :=
        degreeOn_add_degreeOn_sdiff_of_subset G (singleton_subset_iff.mpr hu) u
      have hcard_er : (V₂ \ {u}).card = q + 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hu), hcardV₂, card_singleton]; omega
      have hind_er : #(G.induce ((V₂ \ {u} : Finset V) : Set V)).edgeFinset ≤ (q + 1).choose 2 :=
        hcard_er ▸ card_induce_le_choose_two G (V₂ \ {u})
      have hchq1 := two_mul_choose_two_add (q + 1)
      nlinarith only [hpart_u, hdeg_self, hadd, hind_er, hchq1]
    have hpart : #G.edgeFinset = #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ +
        #(G.induce (V₂ : Set V)).edgeFinset := card_edgeFinset_eq_partition G V₁
    have hs_le : S₁.card ≤ b + 1 :=
      (card_boundaryNeighbors_bounds (by omega) (by omega) hconn hG hv₀).2.trans hΔ.le
    by_cases hr4 : r ≤ 4
    · have hv1 : #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ ≤
          ((b + 2) * (b + 1) + S₁.card) / 2 :=
        (two_mul_card_edgeFinset_le_of_maxDegree_eq_add_one (by omega) (by omega)
          hconn hG hv₀ hΔ).1
      have hlin : 2 * #G.edgeFinset ≤ (b + 2) * (b + 1) + (b + 1) + q * (q + 1) + 8 := by omega
      nlinarith only [hb, hq_le, hlow, hch4, hchq, hlin]
    · have hr5 : 5 ≤ r := by omega
      let A₁ : Finset V := G.neighborFinset u ∩ V₁
      have hA₁_card : A₁.card = b + 1 - r := by rw [← degreeOn_apply G V₁ u]; omega
      have hnot_v₀ : v₀ ∉ A₁ := fun h ↦ (mem_sdiff.mp hu).2
        (mem_insert_of_mem ((G.mem_neighborFinset v₀ u).mpr
          (((G.mem_neighborFinset u v₀).mp (mem_inter.mp h).1).symm)))
      have hA₁_N : ∀ w ∈ A₁, w ∈ G.neighborFinset v₀ := fun w hw ↦
        (mem_insert.mp (mem_inter.mp hw).2).elim (fun h ↦ absurd (h ▸ hw) hnot_v₀) id
      have hA₁_sub : A₁ ⊆ S₁ := fun w hw ↦ mem_filter.mpr ⟨hA₁_N w hw, by
        rw [degreeOn_apply]
        exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr
          (((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm), hu⟩⟩⟩
      have hA₁_deg : ∀ w ∈ A₁, G.degree w ≤ b + 4 - r := fun w hw ↦ by
        have hadj_wu : G.Adj w u := ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm
        set Nu : Finset V := insert u (G.neighborFinset u)
        have hNuV₁_eq : Nu ∩ V₁ = A₁ := by
          ext z; simp only [Nu, A₁, mem_inter, mem_insert, or_and_right]
          exact ⟨fun h ↦ h.elim (fun ⟨hzu, hzV₁⟩ ↦ absurd (hzu ▸ hzV₁) (mem_sdiff.mp hu).2) id,
            Or.inr⟩
        have hdeg_NuV₁ : degreeOn G (Nu ∩ V₁) w ≤ b - r := by
          rw [hNuV₁_eq]; have h1 := degreeOn_not_mem_le G hw; rw [hA₁_card] at h1; omega
        have hdeg_NuV₂ : degreeOn G (Nu ∩ V₂) w ≤ 2 := by
          have h1 : degreeOn G (Nu ∩ V₂) w ≤ degreeOn G V₂ w := by
            rw [degreeOn_apply, degreeOn_apply]
            exact card_le_card (inter_subset_inter_left inter_subset_right)
          exact h1.trans (degreeOn_v2_le_two hG.1 (by omega) (hA₁_N w hw))
        have hdisj : Disjoint (Nu ∩ V₁) (Nu ∩ V₂) :=
          disjoint_left.mpr fun z hz1 hz2 ↦ (mem_sdiff.mp (mem_inter.mp hz2).2).2
            (mem_inter.mp hz1).2
        have hun : (Nu ∩ V₁) ∪ (Nu ∩ V₂) = Nu := by
          ext z; simp only [mem_union, mem_inter, V₂, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hz ↦ if h1 : z ∈ V₁ then Or.inl ⟨hz, h1⟩ else Or.inr ⟨hz, h1⟩⟩
        have hNu_split : degreeOn G Nu w = degreeOn G (Nu ∩ V₁) w + degreeOn G (Nu ∩ V₂) w := by
          rw [← degreeOn_union_disjoint G hdisj w, hun]
        have hsum_w := degreeOn_add_degreeOn_sdiff G Nu w
        by_contra hgt_w
        have hbound : degreeOn G (Finset.univ \ Nu) w + G.degree u ≤ b + 3 :=
          degreeOn_compl_closed_le_of_adj hG.1 hadj_wu (by omega) (by omega)
        omega
      have hS₁V₁ : S₁ ⊆ V₁ := (filter_subset _ _).trans (subset_insert _ _)
      have hsum_A₁ : ∑ w ∈ A₁, G.degree w ≤ (b + 1 - r) * (b + 4 - r) := by
        have h1 := sum_le_card_mul A₁ hA₁_deg; rw [hA₁_card] at h1; exact h1
      have hsum_S₁A₁ : ∑ w ∈ S₁ \ A₁, G.degree w ≤ (S₁.card - (b + 1 - r)) * b := by
        have h1 := sum_le_card_mul (S₁ \ A₁) fun w hw ↦
          clm_dvi (by omega) (by omega) hconn hG hv₀ (Or.inl hΔ)
            (mem_filter.mp (mem_sdiff.mp hw).1).1 (mem_filter.mp (mem_sdiff.mp hw).1).2
        rw [card_sdiff_of_subset hA₁_sub, hA₁_card] at h1; exact h1
      have hsum_V₁S₁ : ∑ w ∈ V₁ \ S₁, G.degree w ≤ (b + 2 - S₁.card) * (b + 1) := by
        have h1 := sum_le_card_mul (V₁ \ S₁) fun w _ ↦ (G.degree_le_maxDegree w).trans hΔ.le
        rw [card_sdiff_of_subset hS₁V₁, hcardV₁] at h1; exact h1
      have hsumV₁_r : (∑ x ∈ V₁, G.degree x) + (r - 4) * (b + 1 - r) + S₁.card ≤
          (b + 2) * (b + 1) := by
        rw [sum_subset_add_sdiff hS₁V₁, sum_subset_add_sdiff hA₁_sub]
        have hm1 : (b + 1 - r) * (b + 4 - r) + (r - 4) * (b + 1 - r) = (b + 1 - r) * b := by
          rw [mul_comm (r - 4), ← mul_add, show b + 4 - r + (r - 4) = b by omega]
        have hm2 := mul_add_sub_mul (hA₁_card ▸ card_le_card hA₁_sub) b
        have hm3 := mul_add_sub_mul (by omega : S₁.card ≤ b + 2) (b + 1)
        nlinarith only [hsum_A₁, hsum_S₁A₁, hsum_V₁S₁, hm1, hm2, hm3]
      have hcross_le : crossEdges G V₁ V₂ ≤ 2 * S₁.card :=
        crossEdges_v1_v2_le_two_mul hG.1 (by omega)
      have hid : 2 * (#(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂) =
          (∑ x ∈ V₁, G.degree x) + crossEdges G V₁ V₂ := two_mul_induce_add_two_mul_cross_eq G V₁
      have hprod_ge : b ≤ (r - 4) * (b + 1 - r) + 4 := by
        have hpos : 0 ≤ (r - 5) * (b - r) := Nat.zero_le _
        have hr_eq : r - 4 = (r - 5) + 1 := by omega
        have hb_eq : b + 1 - r = (b - r) + 1 := by omega
        have hsum_eq : (r - 5) + (b - r) + 5 = b := by omega
        nlinarith only [hpos, hr_eq, hb_eq, hsum_eq]
      have hlin : 2 * #G.edgeFinset + b ≤
          (b + 2) * (b + 1) + (b + 1) + q * (q + 1) + 2 * r + 4 := by omega
      nlinarith only [hb, hq_le, hr_le_q1, hlow, hch4, hchq, hlin]

/-- For `11 ≤ b` and `2 * b + 1 ≤ Fintype.card V ≤ 2 * b + 3`, when `G.maxDegree = b + 1` is
attained at `v₀`, at most `b + 2 - s` vertices of `G` (all inside
`insert v₀ (G.neighborFinset v₀)`) have degree `b + 1`, where `s` is the number of boundary
neighbors of `v₀`. -/
theorem card_v1_degree_eq_add_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 11 ≤ b)
    (hn_low : 2 * b + 1 ≤ Fintype.card V) (hn_high : Fintype.card V ≤ 2 * b + 3)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ : V}
    (hv₀ : G.degree v₀ = G.maxDegree) (hΔ : G.maxDegree = b + 1) :
    ((insert v₀ (G.neighborFinset v₀)).filter fun x ↦ G.degree x = b + 1).card ≤
      b + 2 - ((G.neighborFinset v₀).filter fun v ↦
        1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card ∧
      (Finset.univ.filter fun x ↦ G.degree x = b + 1).card ≤
        b + 2 - ((G.neighborFinset v₀).filter fun v ↦
          1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card := by
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hS₁V₁ : S₁ ⊆ V₁ := (filter_subset _ _).trans (subset_insert _ _)
  have hcardV₁ : V₁.card = b + 2 := by rw [card_closed_neighborhood, hv₀, hΔ]
  have hsub1 : (Finset.univ.filter fun x ↦ G.degree x = b + 1) ⊆ V₁ \ S₁ := fun x hx ↦ by
    have hdegx : G.degree x = b + 1 := (mem_filter.mp hx).2
    have hxV₁ : x ∈ V₁ := by
      by_contra hx_not
      have hle := degree_le_b_of_mem_v2_of_maxDegree_eq_add_one hb hn_low hn_high hconn hG hv₀
        hΔ (mem_sdiff.mpr ⟨mem_univ x, hx_not⟩)
      omega
    refine mem_sdiff.mpr ⟨hxV₁, fun hxS₁ ↦ ?_⟩
    obtain ⟨hxN, hx1⟩ := mem_filter.mp hxS₁
    have hle := clm_dvi (by omega) (by omega) hconn hG hv₀ (Or.inl hΔ) hxN hx1
    omega
  have h2 : (Finset.univ.filter fun x ↦ G.degree x = b + 1).card ≤ b + 2 - S₁.card := by
    have hc := card_le_card hsub1
    rw [card_sdiff_of_subset hS₁V₁, hcardV₁] at hc; exact hc
  exact ⟨(card_le_card (filter_subset_filter _ (subset_univ _))).trans h2, h2⟩

/-- For `11 ≤ b` and `2 * b + 1 ≤ Fintype.card V ≤ 2 * b + 3`, when `G.maxDegree = b + 1` is
attained at `v₀`, the global degree sum satisfies
`2 * #G.edgeFinset ≤ b * Fintype.card V + (b + 2 - s)`, where `s` is the number of boundary
neighbors of `v₀`. -/
theorem two_mul_card_edgeFinset_le_of_v2_degree_le_b {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hb : 11 ≤ b)
    (hn_low : 2 * b + 1 ≤ Fintype.card V) (hn_high : Fintype.card V ≤ 2 * b + 3)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free) {v₀ : V}
    (hv₀ : G.degree v₀ = G.maxDegree) (hΔ : G.maxDegree = b + 1) :
    2 * #G.edgeFinset ≤
      b * Fintype.card V +
        (b + 2 - ((G.neighborFinset v₀).filter fun v ↦
          1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v).card) := by
  set H : Finset V := Finset.univ.filter fun x ↦ G.degree x = b + 1
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦
    1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) v
  have hH_le : H.card ≤ b + 2 - S₁.card :=
    (card_v1_degree_eq_add_one_le hb hn_low hn_high hconn hG hv₀ hΔ).2
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hpart := sum_subset_add_sdiff (subset_univ H) fun x ↦ G.degree x
  have hsumH : ∑ x ∈ H, G.degree x = H.card * (b + 1) := by
    rw [sum_congr rfl fun x hx ↦ (mem_filter.mp hx).2, sum_const, smul_eq_mul]
  have hsum_rest : ∑ x ∈ Finset.univ \ H, G.degree x ≤ (Fintype.card V - H.card) * b := by
    have h1 := sum_le_card_mul (Finset.univ \ H) (f := fun x ↦ G.degree x) (c := b) fun x hx ↦ by
      have hx_not : G.degree x ≠ b + 1 := fun h ↦
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ x, h⟩)
      have hmax := (G.degree_le_maxDegree x).trans hΔ.le
      omega
    rw [card_sdiff_of_subset (subset_univ H), card_univ] at h1; exact h1
  have hmul : H.card * b + (Fintype.card V - H.card) * b = b * Fintype.card V :=
    (mul_add_sub_mul (card_le_univ H) b).trans (mul_comm _ _)
  nlinarith only [hH_le, hhand, hpart, hsumH, hsum_rest, hmul]

/-- Every connected `(doubleStar 3 b)`-free extremal graph on `b + 5 ≤ n < 2 * (b + 4)` vertices
with `3 < b` has maximum degree `b`, edge count `b * n / 2`, and is nearly `b`-regular whenever
`b ≤ 10` or `11 ≤ b` with `n ∉ {2 * b + 1, 2 * b + 2}`. -/
theorem clm_nneq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hlt : Fintype.card V < 2 * (b + 4))
    (hcase : b ≤ 10 ∨ (11 ≤ b ∧ Fintype.card V ≠ 2 * b + 1 ∧ Fintype.card V ≠ 2 * b + 2))
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free) :
    G.maxDegree = b ∧ #G.edgeFinset = b * Fintype.card V / 2 ∧ G.IsNearlyRegular b := by
  classical
  have hΔ_low := lem_maxdegree_lower (a := 3) (by omega) hG
  have hΔ_up := maxDegree_le_add_one_of_lt_two_mul hb hn hlt hconn hG
  have hΔ_eq : G.maxDegree = b := by
    by_contra hne
    have hΔ1 : G.maxDegree = b + 1 := by omega
    have _ : Nonempty V := hconn.nonempty
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    have hv₀_eq : G.degree v₀ = G.maxDegree := hv₀.symm
    set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
    set V₂ : Finset V := Finset.univ \ V₁
    set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
    let q : ℕ := Fintype.card V - (b + 4)
    have hq1 : 1 ≤ q := by omega
    have hcardV₂ : V₂.card = q + 2 := by rw [card_sdiff_closed_neighborhood, hv₀_eq, hΔ1]; omega
    have hs_bounds : 1 ≤ S₁.card ∧ S₁.card ≤ G.maxDegree :=
      card_boundaryNeighbors_bounds hb hn hconn hG hv₀_eq
    have hs_pos : 1 ≤ S₁.card := hs_bounds.1
    have hs_le : S₁.card ≤ b + 1 := hs_bounds.2.trans hΔ1.le
    have hlow_clq := choose_b_add_four_add_choose_le hG (q := q) (by omega) (by omega)
    have hch4 := two_mul_choose_two_add (b + 4)
    have hchq := two_mul_choose_two_add q
    by_cases hqb : b ≤ q
    · have hbase : 2 * (#(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂) + S₁.card ≤
          (b + 2) * (b + 1) + crossEdges G V₁ V₂ :=
        two_mul_v1_add_cross_add_card_le hb hn hconn hG hv₀_eq hΔ1
      have hV₂_sum : crossEdges G V₁ V₂ + 2 * #(G.induce (V₂ : Set V)).edgeFinset ≤
          (q + 2) * (b + 1) := by
        rw [crossEdges_comm, crossEdges_apply, two_mul_card_edgeFinset_induce_eq_sum_degreeOn,
          ← sum_add_distrib, sum_congr rfl fun u _ ↦ degreeOn_add_degreeOn_sdiff G V₁ u]
        have h1 := sum_le_card_mul V₂ fun u _ ↦ (G.degree_le_maxDegree u).trans hΔ1.le
        rw [hcardV₂] at h1; exact h1
      have hpart : #G.edgeFinset = #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ +
          #(G.induce (V₂ : Set V)).edgeFinset := card_edgeFinset_eq_partition G V₁
      have hprod_pos : 0 ≤ (q - b) * (q - 2) := Nat.zero_le _
      have hq_sub : q - b + b = q := Nat.sub_add_cancel hqb
      have hq2_sub : q - 2 + 2 = q := by omega
      nlinarith only [hb, hq1, hqb, hs_pos, hlow_clq, hch4, hchq, hbase, hV₂_sum, hpart,
        hprod_pos, hq_sub, hq2_sub]
    · have hq_lt_b : q + 1 ≤ b := by omega
      have htot : #G.edgeFinset ≤ ((b + 2) * (b + 1) + S₁.card) / 2 + V₂.card.choose 2 :=
        (two_mul_card_edgeFinset_le_of_maxDegree_eq_add_one hb hn hconn hG hv₀_eq hΔ1).2
      have hchq2 := two_mul_choose_two_add (q + 2)
      have h2tot : 2 * #G.edgeFinset ≤ (b + 3) * (b + 1) + (q + 2) * (q + 1) := by
        rw [hcardV₂] at htot
        have hdiv : 2 * (((b + 2) * (b + 1) + S₁.card) / 2) ≤ (b + 2) * (b + 1) + S₁.card :=
          Nat.mul_div_le _ 2
        nlinarith only [htot, hs_le, hchq2, hdiv]
      rcases hcase with hb10 | ⟨hb11, hn1, hn2⟩
      · nlinarith only [hb, hq1, hq_lt_b, hb10, hlow_clq, hch4, hchq, h2tot]
      · by_cases hq_le4 : q ≤ b - 4
        · have hlow_har : b * Fintype.card V / 2 ≤ #G.edgeFinset := by
            rw [card_edgeFinset_of_isExtremal_free hG]
            exact eq_lowerbound_extremalNumber_doubleStar (a := 3) (by omega)
          have hconc : b ≤ q * (b - 3 - q) + 4 := by
            have hpos : 0 ≤ (q - 1) * (b - 4 - q) := Nat.zero_le _
            have h1 : q - 1 + 1 = q := by omega
            have h2 : b - 4 - q + 1 = b - 3 - q := by omega
            have h3 : (q - 1) + (b - 4 - q) + 5 = b := by omega
            nlinarith only [hpos, h1, h2, h3]
          have hgap : (b + 3) * (b + 1) + (q + 2) * (q + 1) + 2 ≤ b * Fintype.card V := by
            have hsub : b - 3 - q + (q + 3) = b := by omega
            have hfn : Fintype.card V = b + 4 + q := by omega
            nlinarith only [hb11, hconc, hsub, hfn]
          omega
        · have hq_eq : q + 1 = b := by omega
          have hn3 : Fintype.card V = 2 * b + 3 := by omega
          have h2deg : 2 * #G.edgeFinset ≤ b * Fintype.card V + (b + 2 - S₁.card) :=
            two_mul_card_edgeFinset_le_of_v2_degree_le_b hb11 (by omega) (by omega)
              hconn hG hv₀_eq hΔ1
          have hsub_s : b + 2 - S₁.card + S₁.card = b + 2 := Nat.sub_add_cancel (by omega)
          nlinarith only [hb11, hq_eq, hn3, hs_pos, hsub_s, hlow_clq, hch4, hchq, h2deg]
  have hdeg_le : ∀ v : V, G.degree v ≤ b := fun v ↦ (G.degree_le_maxDegree v).trans hΔ_eq.le
  have hedges_le : #G.edgeFinset ≤ b * Fintype.card V / 2 := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum := sum_le_card_mul Finset.univ fun v _ ↦ hdeg_le v
    rw [card_univ, mul_comm] at hsum; omega
  have hedges_ge : b * Fintype.card V / 2 ≤ #G.edgeFinset := by
    rw [card_edgeFinset_of_isExtremal_free hG]
    exact eq_lowerbound_extremalNumber_doubleStar (a := 3) (by omega)
  have hedges_eq : #G.edgeFinset = b * Fintype.card V / 2 := le_antisymm hedges_le hedges_ge
  exact ⟨hΔ_eq, hedges_eq,
    isNearlyRegular_iff_forall_degree_le_and_card_edgeFinset_eq.mpr ⟨hdeg_le, hedges_eq⟩⟩

end Papers.arxiv_2604_15806
