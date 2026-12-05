module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2606_27120.Game
public import Papers.arxiv_2606_27120.TriangleFree
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Maximum Edge Girth and Subcubic Graphs

This module formalizes Section 4 of Jakovac, Klavžar, Mikalački, and
Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_27120.edgeGirth`, `Papers.arxiv_2606_27120.maxEdgeGirth`: the minimum
  length $\ell_G(e)$ of a cycle containing an edge $e$ and the maximum edge girth
  $g^\ast(G) = \max \{ \ell_G(e) : e \in E(G) \}$.
* `Papers.arxiv_2606_27120.sabotageNumber_le_maxEdgeGirth`: Theorem `\label{thm:subcubic}`,
  proving $\mathrm{sab}(G) \le g^\ast(G)$ for every connected, subcubic, bridgeless finite graph on
  at least two vertices.
* `Papers.arxiv_2606_27120.sabotageNumber_pathGraph_two_boxProd_pathGraph`: sharpness of the
  bound on the grid graphs $P_2 \square P_n$ ($n \ge 4$), where
  $\mathrm{sab}(P_2 \square P_n) = 4 = g^\ast(P_2 \square P_n)$ via the forbidden subgraph of
  Figure `\label{fig:p2-4-subgraph}`.
* `Papers.arxiv_2606_27120.subcubicGadgetCycle`,
  `Papers.arxiv_2606_27120.maxEdgeGirth_subcubicGadgetCycle_sub_sabotageNumber_ge`: the cubic
  graph family $G_m$ ($m \ge 3$) of Figure `\label{fig:subcubic}` and Proposition `\label{prp:Gm}`,
  showing $g^\ast(G_m) - \mathrm{sab}(G_m) \ge 2m - 6$ for $m \ge 4$.

## Source correspondence

* `\label{sec:subcubic}`: `edgeGirth`, `maxEdgeGirth`, `exists_isCycle_of_not_isBridge`,
  `edgeGirth_le_length_of_isCycle`, `edgeGirth_le_maxEdgeGirth`, `maxEdgeGirth_le_iff`.
* `\label{thm:subcubic}`: `sabotageNumber_le_maxEdgeGirth`.
* `\label{fig:p2-4-subgraph}`: `isContained_forbiddenSubgraph2_pathGraph_two_boxProd_pathGraph`,
  `sabotageNumber_pathGraph_two_boxProd_pathGraph`.
* `\label{fig:subcubic}` & `\label{prp:Gm}`: `subcubicGadgetCycle`,
  `maxEdgeGirth_subcubicGadgetCycle`, `sabotageNumber_subcubicGadgetCycle_le`,
  `maxEdgeGirth_subcubicGadgetCycle_sub_sabotageNumber_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

/-! ### Maximum Edge Girth -/

section MaxEdgeGirth

/-- Minimum length $\ell_G(e)$ of a cycle in `G` containing the edge `e` (or `0` when `e` lies in
no cycle of `G`). -/
noncomputable def edgeGirth {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  sInf { k : ℕ | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges ∧ p.length = k }

theorem edgeGirth_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    edgeGirth G e =
      sInf { k : ℕ | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges ∧ p.length = k } :=
  rfl

/-- Maximum edge girth $g^\ast(G) = \max \{ \ell_G(e) : e \in E(G) \}$ of a finite simple graph `G`
(equal to `0` when `G` has no edges). -/
noncomputable def maxEdgeGirth {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact sSup (edgeGirth G '' (G.edgeFinset : Set (Sym2 V)))

theorem maxEdgeGirth_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    maxEdgeGirth G = sSup (edgeGirth G '' (G.edgeFinset : Set (Sym2 V))) := by
  unfold maxEdgeGirth; convert rfl

/-- If `e ∈ G.edgeSet` is not a bridge of `G`, there exists a cycle containing `e` whose length
attains `edgeGirth G e`. -/
theorem exists_isCycle_of_not_isBridge {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hbr : ¬G.IsBridge e) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges ∧ p.length = edgeGirth G e := by
  have hcyc : ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges := by
    have hiff := G.isBridge_iff_forall_cycle_notMem he
    by_contra hno
    push Not at hno
    exact hbr (hiff.mpr fun u p hp ↦ hno u p hp)
  obtain ⟨u₀, p₀, hp₀, he₀⟩ := hcyc
  have hmem : edgeGirth G e ∈
      { k : ℕ | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges ∧ p.length = k } :=
    Nat.sInf_mem ⟨p₀.length, u₀, p₀, hp₀, he₀, rfl⟩
  exact hmem

/-- Any cycle containing `e` bounds `edgeGirth G e` from above by its length. -/
theorem edgeGirth_le_length_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) {e : Sym2 V} (he : e ∈ p.edges) :
    edgeGirth G e ≤ p.length :=
  Nat.sInf_le ⟨u, p, hp, he, rfl⟩

/-- Every edge `e ∈ G.edgeSet` satisfies `edgeGirth G e ≤ maxEdgeGirth G`. -/
theorem edgeGirth_le_maxEdgeGirth {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    edgeGirth G e ≤ maxEdgeGirth G := by
  classical
  rw [maxEdgeGirth_def]
  exact le_csSup (G.edgeFinset.finite_toSet.image (edgeGirth G)).bddAbove
    ⟨e, mem_edgeFinset.mpr he, rfl⟩

/-- When `G` has at least one edge, `maxEdgeGirth G ≤ B` iff `edgeGirth G e ≤ B` for every
`e ∈ G.edgeSet`. -/
theorem maxEdgeGirth_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) (B : ℕ) :
    maxEdgeGirth G ≤ B ↔ ∀ e ∈ G.edgeSet, edgeGirth G e ≤ B := by
  classical
  refine ⟨fun h e he ↦ (edgeGirth_le_maxEdgeGirth he).trans h, fun h ↦ ?_⟩
  rw [maxEdgeGirth_def]
  obtain ⟨e₀, he₀⟩ := hne
  refine csSup_le ⟨edgeGirth G e₀, e₀, mem_edgeFinset.mpr he₀, rfl⟩ ?_
  rintro _ ⟨e, he, rfl⟩
  exact h e (mem_edgeFinset.mp he)

end MaxEdgeGirth

/-! ### Theorem `\label{thm:subcubic}`: Subcubic Bridgeless Bound -/

section SubcubicBound

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {e : Sym2 V}, e ∈ p.edges → ∀ x ∈ e, x ∈ p.support
  | _, _, .nil, _, h, _, _ => by simp at h
  | a, _, .cons h p, e, he, x, hx => by
      simp only [Walk.edges_cons, List.mem_cons] at he
      simp only [Walk.support_cons, List.mem_cons]
      rcases he with rfl | he
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Walk.start_mem_support p)
      · exact Or.inr (mem_support_of_mem_edges p he x hx)

private lemma toFinset_support_card_eq_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  have hsub : p.support.toFinset = p.support.dropLast.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    refine ⟨fun hx ↦ ?_, fun hx ↦ List.dropLast_subset p.support hx⟩
    have hsplit := List.dropLast_append_getLast (Walk.support_ne_nil p)
    rw [← hsplit, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hx
    · rw [Walk.getLast_support]
      cases p with
      | nil => exact absurd Walk.Nil.nil hp.not_nil
      | cons _ q =>
          simp only [Walk.support_cons]
          cases q with
          | nil => simp
          | cons _ _ => simp
  rw [hsub, List.toFinset_card_of_nodup hp.nodup_dropLast_support, List.length_dropLast,
    Walk.length_support]
  omega

private lemma isCycle_exists_two_adj_in_support {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u u} (hp : p.IsCycle) (hv : v ∈ p.support) :
    ∃ x₁ x₂ : V, x₁ ∈ p.support ∧ x₂ ∈ p.support ∧ G.Adj v x₁ ∧ G.Adj v x₂ ∧ x₁ ≠ x₂ := by
  obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hlen3 : 3 ≤ p.length := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have hi_lt : i < p.length ∨ i = p.length := lt_or_eq_of_le hi_le
  have hbase : ∀ j : ℕ, j < p.length →
      ∃ x₁ x₂ : V, x₁ ∈ p.support ∧ x₂ ∈ p.support ∧
        G.Adj (p.getVert j) x₁ ∧ G.Adj (p.getVert j) x₂ ∧ x₁ ≠ x₂ := by
    intro j hj
    refine ⟨p.getVert (j + 1), if j = 0 then p.getVert (p.length - 1) else p.getVert (j - 1),
      p.getVert_mem_support (j + 1), ?_, p.adj_getVert_succ hj, ?_, ?_⟩
    · split_ifs <;> exact p.getVert_mem_support _
    · split_ifs with hj0
      · subst hj0
        have hlast : p.getVert (p.length - 1 + 1) = p.getVert 0 := by
          have : p.length - 1 + 1 = p.length := by omega
          rw [this, Walk.getVert_length, Walk.getVert_zero]
        exact hlast ▸ (p.adj_getVert_succ (by omega : p.length - 1 < p.length)).symm
      · have hj' : j - 1 + 1 = j := by omega
        have hadj := p.adj_getVert_succ (by omega : j - 1 < p.length)
        rw [hj'] at hadj
        exact hadj.symm
    · split_ifs with hj0
      · subst hj0
        intro heq
        have hinj := hp.getVert_injOn' (show 1 ∈ {i | i ≤ p.length - 1} by simp; omega)
          (show p.length - 1 ∈ {i | i ≤ p.length - 1} by simp) heq
        omega
      · exact (hp.getVert_sub_one_ne_getVert_add_one (by omega)).symm
  rcases hi_lt with hi | rfl
  · exact hbase i hi
  · have hzero : p.getVert p.length = p.getVert 0 := by
      rw [Walk.getVert_length, Walk.getVert_zero]
    exact hzero ▸ hbase 0 (by omega)

private lemma at_most_one_exit_of_two_adj_in_set {V : Type*}
    {G : SimpleGraph V} {S : Finset V} {v : V} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v ≤ 3)
    (htwo : ∃ x₁ x₂ : V, x₁ ∈ S ∧ x₂ ∈ S ∧ G.Adj v x₁ ∧ G.Adj v x₂ ∧ x₁ ≠ x₂) :
    ∀ y₁ ∉ S, ∀ y₂ ∉ S, G.Adj v y₁ → G.Adj v y₂ → y₁ = y₂ := by
  classical
  obtain ⟨x₁, x₂, hx₁S, hx₂S, hvx₁, hvx₂, hx₁₂⟩ := htwo
  intro y₁ hy₁S y₂ hy₂S hvy₁ hvy₂
  by_contra hy₁₂
  have hy₁_x₁ : y₁ ≠ x₁ := fun h ↦ hy₁S (h ▸ hx₁S)
  have hy₁_x₂ : y₁ ≠ x₂ := fun h ↦ hy₁S (h ▸ hx₂S)
  have hy₂_x₁ : y₂ ≠ x₁ := fun h ↦ hy₂S (h ▸ hx₁S)
  have hy₂_x₂ : y₂ ≠ x₂ := fun h ↦ hy₂S (h ▸ hx₂S)
  have hsub : ({x₁, x₂, y₁, y₂} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({x₁, x₂, y₁, y₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hy₁₂]
    · simp [hy₁_x₂.symm, hy₂_x₂.symm]
    · simp [hx₁₂, hy₁_x₁.symm, hy₂_x₁.symm]
  have hle := Finset.card_le_card hsub
  rw [hcard, card_neighborFinset_eq_degree] at hle
  omega

private lemma sabotageVal_le_card_union_of_at_most_one_exit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {rem₀ : Finset (Sym2 V)}
    (hexit : ∀ v ∈ S, ∀ y₁ ∉ S, ∀ y₂ ∉ S, G.Adj v y₁ → G.Adj v y₂ → y₁ = y₂)
    (hsubG : ∀ e ∈ rem₀, e ∈ G.edgeSet) :
    ∀ n : ℕ, ∀ (v : V) (vis : Finset V) (rem : Finset (Sym2 V)),
      rem.card ≤ n → rem ⊆ rem₀ → v ∈ S →
      ((∀ y ∉ S, s(v, y) ∉ rem) → sabotageRunnerVal v vis rem ≤ (vis ∪ S).card) ∧
        sabotageBlockerVal v vis rem ≤ (vis ∪ S).card
  | 0, v, vis, rem, hcard, _, _ => by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
      simp [Finset.card_le_card Finset.subset_union_left]
  | n + 1, v, vis, rem, hcard, hrem, hvS => by
      have hrunner : ∀ (rem' : Finset (Sym2 V)),
          rem'.card ≤ n + 1 → rem' ⊆ rem₀ → (∀ y ∉ S, s(v, y) ∉ rem') →
          sabotageRunnerVal v vis rem' ≤ (vis ∪ S).card := by
        intro rem' hcard' hrem' hno
        rw [sabotageRunnerVal_le_iff]
        refine ⟨Finset.card_le_card Finset.subset_union_left, fun w _ hmem ↦ ?_⟩
        have hwS : w ∈ S := by by_contra hwS; exact hno w hwS hmem
        have hins : insert w vis ∪ S = vis ∪ S := by
          rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right vis hwS)]
        have hlt : (rem'.erase s(v, w)).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hmem; omega
        rw [← hins]
        exact (sabotageVal_le_card_union_of_at_most_one_exit hexit hsubG n w (insert w vis)
          (rem'.erase s(v, w)) hlt ((Finset.erase_subset _ _).trans hrem') hwS).2
      refine ⟨hrunner rem hcard hrem, ?_⟩
      rcases rem.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
      · simpa using Finset.card_le_card Finset.subset_union_left
      · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
        by_cases hex : ∃ y ∉ S, s(v, y) ∈ rem
        · obtain ⟨y, hyS, hymem⟩ := hex
          have hlt : (rem.erase s(v, y)).card ≤ n := by
            have := Finset.card_erase_lt_of_mem hymem; omega
          refine ⟨s(v, y), hymem, hrunner (rem.erase s(v, y))
            (by omega) ((Finset.erase_subset _ _).trans hrem) fun z hzS hmem ↦ ?_⟩
          have hzy : z = y := hexit v hvS z hzS y hyS
            (G.mem_edgeSet.mp (hsubG _ (hrem (Finset.mem_of_mem_erase hmem))))
            (G.mem_edgeSet.mp (hsubG _ (hrem hymem)))
          subst hzy
          exact (Finset.mem_erase.mp hmem).1 rfl
        · push Not at hex
          have hlt : (rem.erase e₀).card ≤ n := by
            have := Finset.card_erase_lt_of_mem he₀; omega
          refine ⟨e₀, he₀, hrunner (rem.erase e₀)
            (by omega) ((Finset.erase_subset _ _).trans hrem) fun z hzS hmem ↦
            hex z hzS (Finset.mem_of_mem_erase hmem)⟩

/-- Core bound of Theorem `\label{thm:subcubic}` when `G.edgeSet.Nonempty`: every subcubic
bridgeless finite graph with at least one edge satisfies `sabotageNumber G ≤ maxEdgeGirth G`. -/
theorem sabotageNumber_le_maxEdgeGirth_of_edgeSet_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeSet.Nonempty)
    (hsub : G.maxDegree ≤ 3) (hbridge : ∀ e, ¬G.IsBridge e) :
    sabotageNumber G ≤ maxEdgeGirth G := by
  classical
  obtain ⟨u₁, u₂, hadj, hval⟩ := exists_adj_sabotageBlockerVal_eq hne
  have he : s(u₁, u₂) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  obtain ⟨w₀, C, hC_cyc, he_in_C, hC_len⟩ := exists_isCycle_of_not_isBridge he (hbridge _)
  set S : Finset V := C.support.toFinset
  have hu₁S : u₁ ∈ S := List.mem_toFinset.mpr
    (mem_support_of_mem_edges C he_in_C u₁ (Sym2.mem_mk_left u₁ u₂))
  have hu₂S : u₂ ∈ S := List.mem_toFinset.mpr
    (mem_support_of_mem_edges C he_in_C u₂ (Sym2.mem_mk_right u₁ u₂))
  have hunion : ({u₁, u₂} : Finset V) ∪ S = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ((rfl | rfl) | hx) <;> assumption, fun hx ↦ Or.inr hx⟩
  have hexit : ∀ v ∈ S, ∀ y₁ ∉ S, ∀ y₂ ∉ S, G.Adj v y₁ → G.Adj v y₂ → y₁ = y₂ := by
    intro v hvS
    obtain ⟨x₁, x₂, hx₁, hx₂, hadj₁, hadj₂, hne₁₂⟩ :=
      isCycle_exists_two_adj_in_support hC_cyc (List.mem_toFinset.mp hvS)
    exact at_most_one_exit_of_two_adj_in_set ((G.degree_le_maxDegree v).trans hsub)
      ⟨x₁, x₂, List.mem_toFinset.mpr hx₁, List.mem_toFinset.mpr hx₂, hadj₁, hadj₂, hne₁₂⟩
  have hbound := (sabotageVal_le_card_union_of_at_most_one_exit hexit
    (fun e he' ↦ mem_edgeFinset.mp (Finset.mem_of_mem_erase he'))
    (G.edgeFinset.erase s(u₁, u₂)).card u₂ {u₁, u₂} (G.edgeFinset.erase s(u₁, u₂))
    le_rfl le_rfl hu₂S).2
  rw [hval, hunion, toFinset_support_card_eq_length hC_cyc, hC_len] at hbound
  exact hbound.trans (edgeGirth_le_maxEdgeGirth he)

/-- **Theorem `\label{thm:subcubic}`**: if `G` is a connected, subcubic, bridgeless finite graph on
at least two vertices, then `sabotageNumber G ≤ maxEdgeGirth G`. -/
theorem sabotageNumber_le_maxEdgeGirth {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hsub : G.maxDegree ≤ 3) (hbridge : ∀ e, ¬G.IsBridge e) :
    sabotageNumber G ≤ maxEdgeGirth G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne : G.edgeSet.Nonempty := by
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact ⟨s(u, _), G.mem_edgeSet.mpr hadj⟩
  exact sabotageNumber_le_maxEdgeGirth_of_edgeSet_nonempty hne hsub hbridge

end SubcubicBound

/-! ### Sharpness on Grid Graphs $P_2 \square P_n$ -/

section GridSharpness

/-- For `n ≥ 4`, the grid graph `pathGraph 2 □ pathGraph n` is connected. -/
theorem connected_pathGraph_two_boxProd_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph 2 □ pathGraph n).Connected :=
  (connected_pathGraph.mpr (by decide)).boxProd (connected_pathGraph.mpr (by omega))

/-- For `n ≥ 4`, the grid graph `pathGraph 2 □ pathGraph n` is subcubic (`maxDegree ≤ 3`). -/
theorem maxDegree_pathGraph_two_boxProd_pathGraph_le_three {n : ℕ}
    [DecidableRel (pathGraph 2 □ pathGraph n).Adj] (hn : 4 ≤ n) :
    (pathGraph 2 □ pathGraph n).maxDegree ≤ 3 := by
  classical
  refine (pathGraph 2 □ pathGraph n).maxDegree_le_of_forall_degree_le 3 fun x ↦ ?_
  rw [degree_boxProd]
  have hd1 : (pathGraph 2).degree x.1 ≤ 1 := by
    have hlt := (pathGraph 2).degree_lt_card_verts x.1
    rw [Fintype.card_fin] at hlt
    omega
  have hd2 : (pathGraph n).degree x.2 ≤ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hle : (pathGraph (k + 3)).degree x.2 ≤ (cycleGraph (k + 3)).degree x.2 :=
      Finset.card_le_card fun y hy ↦ by
        rw [mem_neighborFinset] at hy ⊢
        exact pathGraph_le_cycleGraph hy
    rw [cycleGraph_degree_three_le] at hle
    exact hle
  omega

private lemma fourCycle_in_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a₁ a₂ : V} {b₁ b₂ : W} (ha : G.Adj a₁ a₂) (hb : H.Adj b₁ b₂) :
    ∃ p : (G □ H).Walk (a₁, b₁) (a₁, b₁),
      p.IsCycle ∧ p.length = 4 ∧
        s((a₁, b₁), (a₂, b₁)) ∈ p.edges ∧ s((a₁, b₁), (a₁, b₂)) ∈ p.edges := by
  let p : (G □ H).Walk (a₁, b₁) (a₁, b₁) :=
    Walk.cons (boxProd_adj_left.mpr ha)
      (Walk.cons (boxProd_adj_right.mpr hb)
        (Walk.cons (boxProd_adj_left.mpr ha.symm)
          (Walk.cons (boxProd_adj_right.mpr hb.symm) Walk.nil)))
  refine ⟨p, ?_, rfl, by simp [p], by simp [p, Sym2.eq_swap]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨(Walk.isPath_def p.tail).mpr (by simp [p, ha.ne.symm, hb.ne, hb.ne.symm]),
    by simp [p]⟩

private lemma edgeSet_mem_of_connected_isBridge {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {e : Sym2 V} (hbr : G.IsBridge e) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    by_contra hnot
    have hwalk_del : ∀ {a b} (w : G.Walk a b), (G.deleteEdges {s(x, y)}).Reachable a b := by
      intro a b w
      induction w with
      | nil => exact Reachable.refl _
      | @cons a b c hadj _ ih =>
          refine (Adj.reachable (⟨hadj, ?_⟩ : (G.deleteEdges {s(x, y)}).Adj a b)).trans ih
          intro hmem
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hmem
          exact hnot (hmem.1 ▸ hadj)
    obtain ⟨w⟩ := hconn x y
    exact hbr (hwalk_del w)

/-- For `n ≥ 4`, `pathGraph 2 □ pathGraph n` is bridgeless. -/
theorem not_isBridge_pathGraph_two_boxProd_pathGraph {n : ℕ} (hn : 4 ≤ n)
    (e : Sym2 (Fin 2 × Fin n)) :
    ¬(pathGraph 2 □ pathGraph n).IsBridge e := by
  intro hbr
  have he : e ∈ (pathGraph 2 □ pathGraph n).edgeSet :=
    edgeSet_mem_of_connected_isBridge (connected_pathGraph_two_boxProd_pathGraph hn) hbr
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    have hadj := he
    rw [mem_edgeSet, boxProd_adj] at hadj
    have hex : ∃ p : (pathGraph 2 □ pathGraph n).Walk (x1, x2) (x1, x2),
        p.IsCycle ∧ s((x1, x2), (y1, y2)) ∈ p.edges := by
      rcases hadj with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · have hxb : ∃ b₂ : Fin n, (pathGraph n).Adj x2 b₂ := by
          by_cases hlt : x2.val + 1 < n
          · exact ⟨⟨x2.val + 1, hlt⟩, pathGraph_adj.mpr (Or.inl rfl)⟩
          · exact ⟨⟨x2.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by simp; omega))⟩
        obtain ⟨b₂, hb⟩ := hxb
        obtain ⟨p, hp, _, hmem, _⟩ := fourCycle_in_boxProd h1 hb
        exact ⟨p, hp, hmem⟩
      · have hxa : ∃ a₂ : Fin 2, (pathGraph 2).Adj x1 a₂ := by
          fin_cases x1
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
        obtain ⟨a₂, ha⟩ := hxa
        obtain ⟨p, hp, _, _, hmem⟩ := fourCycle_in_boxProd ha h2
        exact ⟨p, hp, hmem⟩
    obtain ⟨p, hp, hmem⟩ := hex
    exact ((pathGraph 2 □ pathGraph n).isBridge_iff_forall_cycle_notMem he).mp hbr p hp hmem

/-- Figure `\label{fig:p2-4-subgraph}`: for `n ≥ 4`, the second forbidden subgraph
`forbiddenSubgraph2` is contained in `pathGraph 2 □ pathGraph n`. -/
theorem isContained_forbiddenSubgraph2_pathGraph_two_boxProd_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    forbiddenSubgraph2 ⊑ pathGraph 2 □ pathGraph n := by
  let f : Fin 7 → Fin 2 × Fin n
    | ⟨0, _⟩ => (0, ⟨0, by omega⟩)
    | ⟨1, _⟩ => (0, ⟨1, by omega⟩)
    | ⟨2, _⟩ => (0, ⟨2, by omega⟩)
    | ⟨3, _⟩ => (1, ⟨1, by omega⟩)
    | ⟨4, _⟩ => (0, ⟨3, by omega⟩)
    | ⟨5, _⟩ => (1, ⟨2, by omega⟩)
    | ⟨6, _⟩ => (1, ⟨0, by omega⟩)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro u v hadj
    rw [forbiddenSubgraph2_adj] at hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
    rcases hadj with h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [f, boxProd_adj, pathGraph_adj]
  · intro u v heq
    fin_cases u <;> fin_cases v <;> simp [f] at heq ⊢

/-- For `n ≥ 4`, the maximum edge girth of `pathGraph 2 □ pathGraph n` is `4`. -/
theorem maxEdgeGirth_pathGraph_two_boxProd_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    maxEdgeGirth (pathGraph 2 □ pathGraph n) = 4 := by
  classical
  have hne : (pathGraph 2 □ pathGraph n).edgeSet.Nonempty := by
    refine ⟨s((0, ⟨0, by omega⟩), (0, ⟨1, by omega⟩)), ?_⟩
    rw [mem_edgeSet, boxProd_adj_right, pathGraph_adj]
    exact Or.inl rfl
  have hle : maxEdgeGirth (pathGraph 2 □ pathGraph n) ≤ 4 := by
    rw [maxEdgeGirth_le_iff hne]
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with ⟨x1, x2⟩
      rcases y with ⟨y1, y2⟩
      rw [mem_edgeSet, boxProd_adj] at he
      rcases he with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · have hxb : ∃ b₂ : Fin n, (pathGraph n).Adj x2 b₂ := by
          by_cases hlt : x2.val + 1 < n
          · exact ⟨⟨x2.val + 1, hlt⟩, pathGraph_adj.mpr (Or.inl rfl)⟩
          · exact ⟨⟨x2.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by simp; omega))⟩
        obtain ⟨b₂, hb⟩ := hxb
        obtain ⟨p, hp, hlen, hmem, _⟩ := fourCycle_in_boxProd h1 hb
        exact (edgeGirth_le_length_of_isCycle hp hmem).trans hlen.le
      · have hxa : ∃ a₂ : Fin 2, (pathGraph 2).Adj x1 a₂ := by
          fin_cases x1
          · exact ⟨1, pathGraph_adj.mpr (Or.inl rfl)⟩
          · exact ⟨0, pathGraph_adj.mpr (Or.inr rfl)⟩
        obtain ⟨a₂, ha⟩ := hxa
        obtain ⟨p, hp, hlen, _, hmem⟩ := fourCycle_in_boxProd ha h2
        exact (edgeGirth_le_length_of_isCycle hp hmem).trans hlen.le
  have hge : 4 ≤ sabotageNumber (pathGraph 2 □ pathGraph n) :=
    four_le_sabotageNumber_forbiddenSubgraph2.trans
      (sabotageNumber_le_of_isContained connected_forbiddenSubgraph2
        (isContained_forbiddenSubgraph2_pathGraph_two_boxProd_pathGraph hn))
  have hsab_le : sabotageNumber (pathGraph 2 □ pathGraph n) ≤
      maxEdgeGirth (pathGraph 2 □ pathGraph n) :=
    sabotageNumber_le_maxEdgeGirth_of_edgeSet_nonempty hne
      (maxDegree_pathGraph_two_boxProd_pathGraph_le_three hn)
      (not_isBridge_pathGraph_two_boxProd_pathGraph hn)
  omega

/-- Sharpness of Theorem `\label{thm:subcubic}`: for every `n ≥ 4`,
`sabotageNumber (pathGraph 2 □ pathGraph n) = 4`. -/
theorem sabotageNumber_pathGraph_two_boxProd_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    sabotageNumber (pathGraph 2 □ pathGraph n) = 4 := by
  classical
  have hne : (pathGraph 2 □ pathGraph n).edgeSet.Nonempty :=
    ⟨s((0, ⟨0, by omega⟩), (0, ⟨1, by omega⟩)), by
      rw [mem_edgeSet, boxProd_adj_right, pathGraph_adj]; exact Or.inl rfl⟩
  have hge : 4 ≤ sabotageNumber (pathGraph 2 □ pathGraph n) :=
    four_le_sabotageNumber_forbiddenSubgraph2.trans
      (sabotageNumber_le_of_isContained connected_forbiddenSubgraph2
        (isContained_forbiddenSubgraph2_pathGraph_two_boxProd_pathGraph hn))
  have hle : sabotageNumber (pathGraph 2 □ pathGraph n) ≤ 4 :=
    (sabotageNumber_le_maxEdgeGirth_of_edgeSet_nonempty hne
      (maxDegree_pathGraph_two_boxProd_pathGraph_le_three hn)
      (not_isBridge_pathGraph_two_boxProd_pathGraph hn)).trans
      (maxEdgeGirth_pathGraph_two_boxProd_pathGraph hn).le
  omega

end GridSharpness

/-! ### Proposition `\label{prp:Gm}`: Cubic Graph Family $G_m$ -/

section SubcubicGadgetCycle

/-- Internal adjacency relation on the 6-vertex cubic gadget of Figure `\label{fig:subcubic}`. -/
def gadgetInternalAdj (k₁ k₂ : Fin 6) : Prop :=
  s(k₁, k₂) ∈
    ({s(0, 1), s(1, 2), s(0, 3), s(3, 4), s(4, 5), s(5, 2), s(1, 4), s(3, 5)} :
      Finset (Sym2 (Fin 6)))

instance instDecidableRelGadgetInternalAdj : DecidableRel gadgetInternalAdj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∈ _))

/-- Adjacency relation for the cubic graph $G_m$ obtained from $C_{2m}$
(`Sum.inl i`) by attaching a 6-vertex cubic gadget (`Sum.inr (r, k)`) along each alternating edge
`u_{2r}u_{2r+1}`. -/
def subcubicGadgetCycleAdj (m : ℕ) :
    Fin (2 * m) ⊕ (Fin m × Fin 6) → Fin (2 * m) ⊕ (Fin m × Fin 6) → Prop
  | Sum.inl i, Sum.inl j =>
      (i.val + 1) % (2 * m) = j.val ∨ (j.val + 1) % (2 * m) = i.val
  | Sum.inl i, Sum.inr (r, k) =>
      (i.val = 2 * r.val ∧ k = 0) ∨ (i.val = 2 * r.val + 1 ∧ k = 2)
  | Sum.inr (r, k), Sum.inl i =>
      (i.val = 2 * r.val ∧ k = 0) ∨ (i.val = 2 * r.val + 1 ∧ k = 2)
  | Sum.inr (r₁, k₁), Sum.inr (r₂, k₂) =>
      r₁ = r₂ ∧ gadgetInternalAdj k₁ k₂

instance instDecidableRelSubcubicGadgetCycleAdj (m : ℕ) :
    DecidableRel (subcubicGadgetCycleAdj m) := fun x y ↦ by
  cases x <;> cases y <;> dsimp [subcubicGadgetCycleAdj] <;> infer_instance

/-- The cubic graph $G_m$ (`m ≥ 3`) from Figure `\label{fig:subcubic}` demonstrating that
$g^\ast(G_m) - \mathrm{sab}(G_m) \ge 2m - 6$ can be arbitrarily large. -/
def subcubicGadgetCycle (m : ℕ) : SimpleGraph (Fin (2 * m) ⊕ (Fin m × Fin 6)) where
  Adj := subcubicGadgetCycleAdj m
  symm := ⟨fun x y ↦ by
    cases x with
    | inl i =>
        cases y with
        | inl j => exact Or.symm
        | inr b => exact id
    | inr a =>
        cases y with
        | inl j => exact id
        | inr b =>
            rcases a with ⟨r₁, k₁⟩; rcases b with ⟨r₂, k₂⟩
            rintro ⟨hr, hk⟩
            exact ⟨hr.symm, by simpa [gadgetInternalAdj, Sym2.eq_swap] using hk⟩⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl i =>
        dsimp [subcubicGadgetCycleAdj]
        intro h
        have hi : i.val < 2 * m := i.isLt
        rcases h with h | h <;>
        · by_cases hlt : i.val + 1 < 2 * m
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · have htop : i.val + 1 = 2 * m := by omega
            rw [htop, Nat.mod_self] at h; omega
    | inr a =>
        rcases a with ⟨r, k⟩
        dsimp [subcubicGadgetCycleAdj]
        rintro ⟨_, hk⟩
        fin_cases k <;> simp [gadgetInternalAdj] at hk⟩

instance instDecidableRelSubcubicGadgetCycle (m : ℕ) :
    DecidableRel (subcubicGadgetCycle m).Adj :=
  instDecidableRelSubcubicGadgetCycleAdj m

@[simp]
private lemma subcubicGadgetCycle_adj_inl_inl (m : ℕ) (i j : Fin (2 * m)) :
    (subcubicGadgetCycle m).Adj (Sum.inl i) (Sum.inl j) ↔
      (i.val + 1) % (2 * m) = j.val ∨ (j.val + 1) % (2 * m) = i.val := Iff.rfl

@[simp]
private lemma subcubicGadgetCycle_adj_inl_inr (m : ℕ) (i : Fin (2 * m)) (r : Fin m) (k : Fin 6) :
    (subcubicGadgetCycle m).Adj (Sum.inl i) (Sum.inr (r, k)) ↔
      (i.val = 2 * r.val ∧ k = 0) ∨ (i.val = 2 * r.val + 1 ∧ k = 2) := Iff.rfl

@[simp]
private lemma subcubicGadgetCycle_adj_inr_inl (m : ℕ) (r : Fin m) (k : Fin 6) (i : Fin (2 * m)) :
    (subcubicGadgetCycle m).Adj (Sum.inr (r, k)) (Sum.inl i) ↔
      (i.val = 2 * r.val ∧ k = 0) ∨ (i.val = 2 * r.val + 1 ∧ k = 2) := Iff.rfl

@[simp]
private lemma subcubicGadgetCycle_adj_inr_inr (m : ℕ) (r₁ : Fin m) (k₁ : Fin 6)
    (r₂ : Fin m) (k₂ : Fin 6) :
    (subcubicGadgetCycle m).Adj (Sum.inr (r₁, k₁)) (Sum.inr (r₂, k₂)) ↔
      r₁ = r₂ ∧ gadgetInternalAdj k₁ k₂ := Iff.rfl

/-- For `m ≥ 3`, `subcubicGadgetCycle m` is connected. -/
theorem connected_subcubicGadgetCycle {m : ℕ} (hm : 3 ≤ m) :
    (subcubicGadgetCycle m).Connected := by
  let u₀ : Fin (2 * m) ⊕ (Fin m × Fin 6) := Sum.inl ⟨0, by omega⟩
  have h_inl : ∀ k : ℕ, (hk : k < 2 * m) →
      (subcubicGadgetCycle m).Reachable u₀ (Sum.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl u₀
    | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (Adj.reachable ?_)
        exact (subcubicGadgetCycle_adj_inl_inl m _ _).mpr (Or.inl (Nat.mod_eq_of_lt hk))
  have h_all : ∀ x, (subcubicGadgetCycle m).Reachable u₀ x := by
    intro x
    cases x with
    | inl i => exact h_inl i.val i.isLt
    | inr p =>
        rcases p with ⟨r, k⟩
        have hu2r : (subcubicGadgetCycle m).Reachable u₀ (Sum.inl ⟨2 * r.val, by omega⟩) :=
          h_inl (2 * r.val) (by omega)
        have h0 : (subcubicGadgetCycle m).Adj
            (Sum.inl ⟨2 * r.val, by omega⟩) (Sum.inr (r, 0)) :=
          Or.inl ⟨rfl, rfl⟩
        have hg : ∀ a b : Fin 6, gadgetInternalAdj a b →
            (subcubicGadgetCycle m).Adj (Sum.inr (r, a)) (Sum.inr (r, b)) :=
          fun a b hab ↦ ⟨rfl, hab⟩
        fin_cases k
        · exact hu2r.trans h0.reachable
        · exact hu2r.trans (h0.reachable.trans (hg 0 1 (by decide)).reachable)
        · exact hu2r.trans ((h0.reachable.trans (hg 0 1 (by decide)).reachable).trans
            (hg 1 2 (by decide)).reachable)
        · exact hu2r.trans (h0.reachable.trans (hg 0 3 (by decide)).reachable)
        · exact hu2r.trans ((h0.reachable.trans (hg 0 3 (by decide)).reachable).trans
            (hg 3 4 (by decide)).reachable)
        · exact hu2r.trans ((h0.reachable.trans (hg 0 3 (by decide)).reachable).trans
            (hg 3 5 (by decide)).reachable)
  have : Nonempty (Fin (2 * m) ⊕ (Fin m × Fin 6)) := ⟨u₀⟩
  exact SimpleGraph.Connected.mk fun x y ↦ (h_all x).symm.trans (h_all y)

private lemma succ_mod_pred_eq {n a : ℕ} (hn : 1 ≤ n) (ha : a < n) :
    ((a + n - 1) % n + 1) % n = a := by
  by_cases ha0 : a = 0
  · subst a
    have h1 : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : a + n - 1 = (a - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (a := a - 1) (b := n) (by omega)]
    rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]

/-- For `m ≥ 3`, every vertex of `subcubicGadgetCycle m` has degree `3` (it is cubic). -/
theorem degree_subcubicGadgetCycle_eq_three {m : ℕ} (hm : 3 ≤ m)
    (x : Fin (2 * m) ⊕ (Fin m × Fin 6)) :
    (subcubicGadgetCycle m).degree x = 3 := by
  rw [← card_neighborFinset_eq_degree]
  cases x with
  | inl i =>
      let inext : Fin (2 * m) := ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
      let iprev : Fin (2 * m) := ⟨(i.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
      let r : Fin m := ⟨i.val / 2, by omega⟩
      let g : Fin (2 * m) ⊕ (Fin m × Fin 6) :=
        if i.val % 2 = 0 then Sum.inr (r, 0) else Sum.inr (r, 2)
      have hset : (subcubicGadgetCycle m).neighborFinset (Sum.inl i) =
          {Sum.inl inext, Sum.inl iprev, g} := by
        ext y
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inl j =>
            simp only [subcubicGadgetCycle_adj_inl_inl, Sum.inl.injEq]
            constructor
            · rintro (h | h)
              · exact Or.inl (Fin.ext h.symm)
              · refine Or.inr (Or.inl (Fin.ext ?_))
                dsimp [iprev]
                by_cases hlt : j.val + 1 < 2 * m
                · rw [Nat.mod_eq_of_lt hlt] at h
                  have h1 : i.val + 2 * m - 1 = j.val + 2 * m := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
                · have htop : j.val + 1 = 2 * m := by omega
                  rw [htop, Nat.mod_self] at h
                  have h1 : i.val + 2 * m - 1 = j.val := by omega
                  rw [h1, Nat.mod_eq_of_lt j.isLt]
            · rintro (rfl | rfl | h)
              · exact Or.inl rfl
              · exact Or.inr (succ_mod_pred_eq (by omega) i.isLt)
              · simp only [g] at h; split_ifs at h
        | inr p =>
            rcases p with ⟨r', k'⟩
            simp only [subcubicGadgetCycle_adj_inl_inr, reduceCtorEq, false_or]
            by_cases heven : i.val % 2 = 0
            · simp only [g, heven, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
              constructor
              · rintro (⟨hi, hk⟩ | ⟨hi, _⟩)
                · exact ⟨Fin.ext (by dsimp [r]; omega), hk⟩
                · omega
              · rintro ⟨hr, hk⟩
                have hrval : r'.val = i.val / 2 := congrArg Fin.val hr
                exact Or.inl ⟨by omega, hk⟩
            · simp only [g, heven, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
              constructor
              · rintro (⟨hi, _⟩ | ⟨hi, hk⟩)
                · omega
                · exact ⟨Fin.ext (by dsimp [r]; omega), hk⟩
              · rintro ⟨hr, hk⟩
                have hrval : r'.val = i.val / 2 := congrArg Fin.val hr
                exact Or.inr ⟨by omega, hk⟩
      have hne1 : (Sum.inl inext : Fin (2 * m) ⊕ (Fin m × Fin 6)) ≠ Sum.inl iprev := by
        intro h
        have hval := congrArg Fin.val (Sum.inl.inj h)
        dsimp [inext, iprev] at hval
        have hsucc := congrArg (fun t ↦ (t + 1) % (2 * m)) hval
        rw [succ_mod_pred_eq (by omega) i.isLt] at hsucc
        by_cases hlt1 : i.val + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt1] at hsucc
          by_cases hlt2 : i.val + 2 < 2 * m
          · rw [Nat.mod_eq_of_lt hlt2] at hsucc; omega
          · have htop : i.val + 2 = 2 * m := by omega
            rw [htop, Nat.mod_self] at hsucc; omega
        · have htop : i.val + 1 = 2 * m := by omega
          rw [htop, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hsucc; omega
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [g]; split_ifs <;> simp
      · simp [hne1, g]; split_ifs <;> simp
  | inr p =>
      rcases p with ⟨r, k⟩
      let u2r : Fin (2 * m) := ⟨2 * r.val, by omega⟩
      let u2r1 : Fin (2 * m) := ⟨2 * r.val + 1, by omega⟩
      have hmem_iff : ∀ y, y ∈ (subcubicGadgetCycle m).neighborFinset (Sum.inr (r, k)) ↔
          (∃ i : Fin (2 * m), y = Sum.inl i ∧
            ((i.val = 2 * r.val ∧ k = 0) ∨ (i.val = 2 * r.val + 1 ∧ k = 2))) ∨
          (∃ k' : Fin 6, y = Sum.inr (r, k') ∧ gadgetInternalAdj k k') := by
        intro y
        rw [mem_neighborFinset]
        cases y with
        | inl i =>
            simp only [subcubicGadgetCycle_adj_inr_inl, reduceCtorEq, false_and, exists_false,
              or_false, Sum.inl.injEq, exists_eq_left']
        | inr q =>
            rcases q with ⟨r', k'⟩
            simp only [subcubicGadgetCycle_adj_inr_inr, reduceCtorEq, false_and, exists_false,
              false_or, Sum.inr.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨hr, hk⟩; exact ⟨k', ⟨hr.symm, rfl⟩, hk⟩
            · rintro ⟨k'', ⟨hr, hk''⟩, hk⟩; exact ⟨hr.symm, hk'' ▸ hk⟩
      have hcard_three : ∀ (a b c : Fin (2 * m) ⊕ (Fin m × Fin 6)),
          a ≠ b → a ≠ c → b ≠ c →
          (∀ y, y ∈ (subcubicGadgetCycle m).neighborFinset (Sum.inr (r, k)) ↔
            y = a ∨ y = b ∨ y = c) →
          ((subcubicGadgetCycle m).neighborFinset (Sum.inr (r, k))).card = 3 := by
        intro a b c hab hac hbc hiff
        have hset : (subcubicGadgetCycle m).neighborFinset (Sum.inr (r, k)) = {a, b, c} := by
          ext y; rw [hiff]; simp
        rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp [hab, hac, hbc]
      have hcard_inr : ∀ (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
          k ≠ 0 → k ≠ 2 →
          (∀ k', gadgetInternalAdj k k' ↔ k' = a ∨ k' = b ∨ k' = c) →
          ((subcubicGadgetCycle m).neighborFinset (Sum.inr (r, k))).card = 3 := by
        intro a b c hab hac hbc hk0 hk2 hiff
        refine hcard_three (Sum.inr (r, a)) (Sum.inr (r, b)) (Sum.inr (r, c))
          (by simp [hab]) (by simp [hac]) (by simp [hbc]) fun y ↦ ?_
        rw [hmem_iff]
        cases y with
        | inl i => simp [hk0, hk2]
        | inr q =>
            rcases q with ⟨r', k'⟩
            simp only [reduceCtorEq, false_and, exists_false, false_or, Sum.inr.injEq,
              Prod.mk.injEq]
            constructor
            · rintro ⟨k'', ⟨rfl, rfl⟩, hk⟩
              rcases (hiff k').mp hk with rfl | rfl | rfl <;> simp
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                exact ⟨_, ⟨rfl, rfl⟩, (hiff _).mpr (by simp)⟩
      fin_cases k <;> dsimp only
      · refine hcard_three (Sum.inl u2r) (Sum.inr (r, 1)) (Sum.inr (r, 3))
          (by simp) (by simp) (by simp) fun y ↦ ?_
        rw [hmem_iff]
        cases y with
        | inl i =>
            dsimp only [u2r]
            simp only [Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, false_and, exists_false, or_false]
            constructor
            · rintro ⟨_, h1, (⟨h2, _⟩ | ⟨_, hfalse⟩)⟩
              · exact h1.trans h2
              · cases hfalse
            · intro h; exact ⟨i, rfl, Or.inl ⟨h, rfl⟩⟩
        | inr q =>
            rcases q with ⟨r', k'⟩
            dsimp only
            simp only [reduceCtorEq, false_and, exists_false, false_or, Sum.inr.injEq,
              Prod.mk.injEq]
            constructor
            · rintro ⟨k'', ⟨rfl, hk'⟩, hk⟩
              fin_cases k'' <;> simp [gadgetInternalAdj] at hk <;> subst hk' <;> simp
            · rintro (⟨rfl, hk'⟩ | ⟨rfl, hk'⟩)
              · exact ⟨1, ⟨rfl, hk'⟩, by decide⟩
              · exact ⟨3, ⟨rfl, hk'⟩, by decide⟩
      · exact hcard_inr 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun k' ↦ by fin_cases k' <;> decide)
      · refine hcard_three (Sum.inl u2r1) (Sum.inr (r, 1)) (Sum.inr (r, 5))
          (by simp) (by simp) (by simp) fun y ↦ ?_
        rw [hmem_iff]
        cases y with
        | inl i =>
            dsimp only [u2r1]
            simp only [Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, false_and, exists_false, or_false]
            constructor
            · rintro ⟨_, h1, (⟨_, hfalse⟩ | ⟨h2, _⟩)⟩
              · cases hfalse
              · exact h1.trans h2
            · intro h; exact ⟨i, rfl, Or.inr ⟨h, rfl⟩⟩
        | inr q =>
            rcases q with ⟨r', k'⟩
            dsimp only
            simp only [reduceCtorEq, false_and, exists_false, false_or, Sum.inr.injEq,
              Prod.mk.injEq]
            constructor
            · rintro ⟨k'', ⟨rfl, hk'⟩, hk⟩
              fin_cases k'' <;> simp [gadgetInternalAdj] at hk <;> subst hk' <;> simp
            · rintro (⟨rfl, hk'⟩ | ⟨rfl, hk'⟩)
              · exact ⟨1, ⟨rfl, hk'⟩, by decide⟩
              · exact ⟨5, ⟨rfl, hk'⟩, by decide⟩
      · exact hcard_inr 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun k' ↦ by fin_cases k' <;> decide)
      · exact hcard_inr 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun k' ↦ by fin_cases k' <;> decide)
      · exact hcard_inr 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun k' ↦ by fin_cases k' <;> decide)

private def subcubicOuterCycleWalk (m : ℕ) (hm : 3 ≤ m) :
    ∀ k : ℕ, k ≤ 2 * m →
      (subcubicGadgetCycle m).Walk (Sum.inl ⟨0, by omega⟩)
        (Sum.inl ⟨k % (2 * m), Nat.mod_lt _ (by omega)⟩)
  | 0, _ => Walk.nil
  | k + 1, hk =>
      (subcubicOuterCycleWalk m hm k (by omega)).append
        (Walk.cons ((subcubicGadgetCycle_adj_inl_inl m _ _).mpr (Or.inl (by
          dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]))) Walk.nil)

private lemma subcubicOuterCycleWalk_length (m : ℕ) (hm : 3 ≤ m) :
    ∀ k (hk : k ≤ 2 * m), (subcubicOuterCycleWalk m hm k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [subcubicOuterCycleWalk, Walk.length_append, Walk.length_cons, Walk.length_nil,
        subcubicOuterCycleWalk_length m hm k (by omega)]

private lemma mem_subcubicOuterCycleWalk_support (m : ℕ) (hm : 3 ≤ m) :
    ∀ k (hk : k ≤ 2 * m) x,
      x ∈ (subcubicOuterCycleWalk m hm k hk).support →
        ∃ idx ≤ k, x = Sum.inl ⟨idx % (2 * m), Nat.mod_lt _ (by omega)⟩
  | 0, _, x, hx => by
      dsimp [subcubicOuterCycleWalk] at hx
      simp only [List.mem_singleton] at hx
      exact ⟨0, le_rfl, hx⟩
  | k + 1, hk, x, hx => by
      simp only [subcubicOuterCycleWalk, Walk.support_append, Walk.support_cons,
        Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨idx, hidx, rfl⟩ := mem_subcubicOuterCycleWalk_support m hm k (by omega) x hx
        exact ⟨idx, by omega, rfl⟩
      · exact ⟨k + 1, le_rfl, rfl⟩

private lemma subcubicOuterCycle_isCycle {m : ℕ} (hm : 3 ≤ m) :
    ∃ p : (subcubicGadgetCycle m).Walk (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩),
      p.IsCycle ∧ p.length = 2 * m ∧
        ∀ i : Fin (2 * m),
          s(Sum.inl i, Sum.inl ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) ∈ p.edges := by
  have hm6 : 6 ≤ 2 * m := by omega
  have hprefix_nodup : ∀ k (hk : k < 2 * m),
      (subcubicOuterCycleWalk m hm k (by omega)).support.Nodup := by
    intro k
    induction k with
    | zero => intro _; simp [subcubicOuterCycleWalk]
    | succ k ih =>
        intro hk
        simp only [subcubicOuterCycleWalk, Walk.support_append, Walk.support_cons,
          Walk.support_nil, List.tail_cons, List.nodup_append, List.nodup_singleton]
        refine ⟨ih (by omega), trivial, fun x hx y hy heq ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        obtain ⟨idx, hidx_le, rfl⟩ :=
          mem_subcubicOuterCycleWalk_support m hm k (by omega) x hx
        have hval := congrArg Fin.val (Sum.inl.inj heq)
        simp only [Nat.mod_eq_of_lt (by omega : idx < 2 * m), Nat.mod_eq_of_lt hk] at hval
        omega
  let w := subcubicOuterCycleWalk m hm (2 * m) le_rfl
  have hw_end : (⟨(2 * m) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := by
    ext; simp
  let p : (subcubicGadgetCycle m).Walk (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) :=
    w.copy rfl (congrArg Sum.inl hw_end)
  have hp_len : p.length = 2 * m := by
    simp only [p, Walk.length_copy, w, subcubicOuterCycleWalk_length]
  have hp_cyc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨(Walk.isPath_def p.tail).mpr ?_, by rw [hp_len]; omega⟩
    have hcons_supp : ∀ {a b} (q : (subcubicGadgetCycle m).Walk a b),
        q.length ≠ 0 → q.support = a :: q.tail.support
      | _, _, Walk.nil, hlen => absurd rfl hlen
      | _, _, Walk.cons _ _, _ => by simp
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    have hnodup_prev := hprefix_nodup (2 * m - 1) (by omega)
    have hsupp_prev : (subcubicOuterCycleWalk m hm (2 * m - 1) (by omega)).support =
        Sum.inl ⟨0, by omega⟩ ::
          (subcubicOuterCycleWalk m hm (2 * m - 1) (by omega)).tail.support :=
      hcons_supp _ (by rw [subcubicOuterCycleWalk_length]; omega)
    rw [hsupp_prev, List.nodup_cons] at hnodup_prev
    have hw_supp : w.support =
        (subcubicOuterCycleWalk m hm (2 * m - 1) (by omega)).support ++
          [Sum.inl ⟨(2 * m) % (2 * m), Nat.mod_lt _ (by omega)⟩] := by
      have hcongr : ∀ a b (ha : a ≤ 2 * m) (hb : b ≤ 2 * m), a = b →
          (subcubicOuterCycleWalk m hm a ha).support =
            (subcubicOuterCycleWalk m hm b hb).support
        | _, _, _, _, rfl => rfl
      rw [hcongr (2 * m) ((2 * m - 1) + 1) le_rfl (by omega) h2m]
      simp [subcubicOuterCycleWalk, Walk.support_append, ← h2m]
    have hp_supp : p.support = w.support := Walk.support_copy _ _ _
    rw [hcons_supp p (by rw [hp_len]; omega), hw_supp, hsupp_prev, List.cons_append] at hp_supp
    rw [(List.cons.inj hp_supp).2, List.nodup_append]
    refine ⟨hnodup_prev.2, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    have hy0 : (Sum.inl ⟨(2 * m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * m) ⊕ (Fin m × Fin 6)) = Sum.inl ⟨0, by omega⟩ := congrArg Sum.inl hw_end
    exact hnodup_prev.1 ((heq.trans hy0) ▸ hx)
  refine ⟨p, hp_cyc, hp_len, fun i ↦ ?_⟩
  have hwalk_edge : ∀ k (hk : k ≤ 2 * m) t (ht : t < k),
      s(Sum.inl ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩,
        Sum.inl ⟨(t + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) ∈
        (subcubicOuterCycleWalk m hm k hk).edges := by
    intro k
    induction k with
    | zero => intro _ t ht; omega
    | succ k ih =>
        intro hk t ht
        simp only [subcubicOuterCycleWalk, Walk.edges_append, List.mem_append]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact Or.inl (ih (by omega) t hlt)
        · exact Or.inr (by simp)
  have hmem := hwalk_edge (2 * m) le_rfl i.val i.isLt
  have hid : (⟨i.val % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = i := by
    ext; exact Nat.mod_eq_of_lt i.isLt
  rw [hid] at hmem
  simpa [p, w] using hmem

private def gadgetBlockGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(0, 2), s(2, 3), s(3, 4), s(4, 1),
     s(2, 5), s(5, 6), s(6, 7), s(7, 4), s(3, 6), s(5, 7)}

@[instance_reducible]
private def instDecidableRelGadgetBlockGraph : DecidableRel gadgetBlockGraph.Adj := by
  intro u v
  unfold gadgetBlockGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  infer_instance

attribute [local instance] instDecidableRelGadgetBlockGraph

private lemma gadgetBlockAdjOf (a b : Fin 8)
    (hab : s(a, b) ∈ ({s(0, 1), s(0, 2), s(2, 3), s(3, 4), s(4, 1),
      s(2, 5), s(5, 6), s(6, 7), s(7, 4), s(3, 6), s(5, 7)} : Set (Sym2 (Fin 8)))) :
    gadgetBlockGraph.Adj a b := by
  unfold gadgetBlockGraph; rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨hab, ?_⟩; rintro rfl; fin_cases a <;> simp at hab

private def gadgetC5 : gadgetBlockGraph.Walk 0 0 :=
  Walk.cons (gadgetBlockAdjOf 0 1 (by simp)) (Walk.cons (gadgetBlockAdjOf 1 4 (by simp))
    (Walk.cons (gadgetBlockAdjOf 4 3 (by simp)) (Walk.cons (gadgetBlockAdjOf 3 2 (by simp))
      (Walk.cons (gadgetBlockAdjOf 2 0 (by simp)) Walk.nil))))

private def gadgetC4a : gadgetBlockGraph.Walk 2 2 :=
  Walk.cons (gadgetBlockAdjOf 2 3 (by simp)) (Walk.cons (gadgetBlockAdjOf 3 6 (by simp))
    (Walk.cons (gadgetBlockAdjOf 6 5 (by simp)) (Walk.cons (gadgetBlockAdjOf 5 2 (by simp))
      Walk.nil)))

private def gadgetC4b : gadgetBlockGraph.Walk 3 3 :=
  Walk.cons (gadgetBlockAdjOf 3 4 (by simp)) (Walk.cons (gadgetBlockAdjOf 4 7 (by simp))
    (Walk.cons (gadgetBlockAdjOf 7 6 (by simp)) (Walk.cons (gadgetBlockAdjOf 6 3 (by simp))
      Walk.nil)))

private def gadgetC3 : gadgetBlockGraph.Walk 5 5 :=
  Walk.cons (gadgetBlockAdjOf 5 6 (by simp)) (Walk.cons (gadgetBlockAdjOf 6 7 (by simp))
    (Walk.cons (gadgetBlockAdjOf 7 5 (by simp)) Walk.nil))

private lemma gadgetBlockGraph_every_edge_in_short_cycle (u v : Fin 8)
    (h : gadgetBlockGraph.Adj u v) :
    ∃ (w : Fin 8) (p : gadgetBlockGraph.Walk w w),
      p.IsCycle ∧ s(u, v) ∈ p.edges ∧ p.length ≤ 5 := by
  have hc5 : gadgetC5.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩
  have hc4a : gadgetC4a.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩
  have hc4b : gadgetC4b.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩
  have hc3 : gadgetC3.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩
  fin_cases u <;> fin_cases v <;> dsimp only <;>
    simp only [gadgetBlockGraph, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h <;> try contradiction
  all_goals first
    | exact ⟨0, gadgetC5, hc5, by decide, by decide⟩
    | exact ⟨2, gadgetC4a, hc4a, by decide, by decide⟩
    | exact ⟨3, gadgetC4b, hc4b, by decide, by decide⟩
    | exact ⟨5, gadgetC3, hc3, by decide, by decide⟩

private def gadgetBlockHom {m : ℕ} (_hm : 3 ≤ m) (r : Fin m) :
    gadgetBlockGraph →g subcubicGadgetCycle m where
  toFun
    | ⟨0, _⟩ => Sum.inl ⟨2 * r.val, by omega⟩
    | ⟨1, _⟩ => Sum.inl ⟨2 * r.val + 1, by omega⟩
    | ⟨2, _⟩ => Sum.inr (r, 0)
    | ⟨3, _⟩ => Sum.inr (r, 1)
    | ⟨4, _⟩ => Sum.inr (r, 2)
    | ⟨5, _⟩ => Sum.inr (r, 3)
    | ⟨6, _⟩ => Sum.inr (r, 4)
    | ⟨7, _⟩ => Sum.inr (r, 5)
  map_rel' {u v} hadj := by
    fin_cases u <;> fin_cases v <;> dsimp only <;>
      simp only [gadgetBlockGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hadj <;> try contradiction
    all_goals
      dsimp [subcubicGadgetCycle, subcubicGadgetCycleAdj]
      first
      | exact Or.inl (Nat.mod_eq_of_lt (by omega))
      | exact Or.inr (Nat.mod_eq_of_lt (by omega))
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
      | exact ⟨rfl, by decide⟩

private lemma gadgetBlockHom_injective {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    Function.Injective (gadgetBlockHom hm r) := by
  intro u v heq
  fin_cases u <;> fin_cases v <;> simp [gadgetBlockHom] at heq ⊢

private def fin6ToBlock : Fin 6 → Fin 8
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 7

private lemma subcubicGadgetCycle_every_edge_in_cycle {m : ℕ} (hm : 3 ≤ m)
    {e : Sym2 (Fin (2 * m) ⊕ (Fin m × Fin 6))} (he : e ∈ (subcubicGadgetCycle m).edgeSet) :
    ∃ (u : Fin (2 * m) ⊕ (Fin m × Fin 6)) (p : (subcubicGadgetCycle m).Walk u u),
      p.IsCycle ∧ e ∈ p.edges ∧ p.length ≤ 2 * m := by
  have hfrom_block : ∀ (r : Fin m) (a b : Fin 8), gadgetBlockGraph.Adj a b →
      ∀ {x y}, gadgetBlockHom hm r a = x → gadgetBlockHom hm r b = y →
      ∃ (u : Fin (2 * m) ⊕ (Fin m × Fin 6)) (p : (subcubicGadgetCycle m).Walk u u),
        p.IsCycle ∧ s(x, y) ∈ p.edges ∧ p.length ≤ 2 * m := by
    intro r a b hab x y ha hb
    obtain ⟨w, p, hp, hmem, hlen⟩ := gadgetBlockGraph_every_edge_in_short_cycle a b hab
    refine ⟨gadgetBlockHom hm r w, p.map (gadgetBlockHom hm r),
      (Walk.isCycle_map_iff_of_injective (gadgetBlockHom_injective hm r)).mpr hp,
      ?_, by simp only [Walk.length_map]; exact hlen.trans (by omega)⟩
    rw [← ha, ← hb, Walk.edges_map, List.mem_map]
    exact ⟨s(a, b), hmem, rfl⟩
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he
    cases x with
    | inl i =>
        cases y with
        | inl j =>
            obtain ⟨p, hp, hlen, hedges⟩ := subcubicOuterCycle_isCycle hm
            rcases he with h | h
            · have hj : j = ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
              rw [hj]
              exact ⟨Sum.inl ⟨0, by omega⟩, p, hp, hedges i, hlen.le⟩
            · have hi : i = ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
              rw [hi, Sym2.eq_swap]
              exact ⟨Sum.inl ⟨0, by omega⟩, p, hp, hedges j, hlen.le⟩
        | inr q =>
            rcases q with ⟨r, k⟩
            rcases i with ⟨iv, hiv⟩
            rcases he with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
            · simp only at hi; subst hi; exact hfrom_block r 0 2 (by decide) rfl rfl
            · simp only at hi; subst hi; exact hfrom_block r 1 4 (by decide) rfl rfl
    | inr p =>
        rcases p with ⟨r, k₁⟩
        cases y with
        | inl i =>
            rcases i with ⟨iv, hiv⟩
            rcases he with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
            · simp only at hi; subst hi; exact hfrom_block r 2 0 (by decide) rfl rfl
            · simp only at hi; subst hi; exact hfrom_block r 4 1 (by decide) rfl rfl
        | inr q =>
            rcases q with ⟨r', k₂⟩; rcases he with ⟨rfl, hk⟩
            refine hfrom_block r (fin6ToBlock k₁) (fin6ToBlock k₂) ?_
              (by fin_cases k₁ <;> rfl) (by fin_cases k₂ <;> rfl)
            fin_cases k₁ <;> fin_cases k₂ <;> simp [gadgetInternalAdj] at hk <;>
              dsimp [fin6ToBlock] <;> decide

/-- For `m ≥ 3`, `subcubicGadgetCycle m` is bridgeless. -/
theorem not_isBridge_subcubicGadgetCycle {m : ℕ} (hm : 3 ≤ m)
    (e : Sym2 (Fin (2 * m) ⊕ (Fin m × Fin 6))) :
    ¬(subcubicGadgetCycle m).IsBridge e := by
  intro hbr
  have he : e ∈ (subcubicGadgetCycle m).edgeSet :=
    edgeSet_mem_of_connected_isBridge (connected_subcubicGadgetCycle hm) hbr
  obtain ⟨u, p, hp, hmem, _⟩ := subcubicGadgetCycle_every_edge_in_cycle hm he
  exact ((subcubicGadgetCycle m).isBridge_iff_forall_cycle_notMem he).mp hbr p hp hmem

private def subcubicCoord (m : ℕ) : Fin (2 * m) ⊕ (Fin m × Fin 6) → ℕ
  | Sum.inl i => (i.val + (2 * m - 2)) % (2 * m)
  | Sum.inr (r, k) =>
      if k = 2 ∨ k = 5 then (2 * r.val + 1 + (2 * m - 2)) % (2 * m)
      else (2 * r.val + (2 * m - 2)) % (2 * m)

private lemma subcubicShift_eq {m x : ℕ} (hm : 3 ≤ m) (hx : x < 2 * m) :
    (x + (2 * m - 2)) % (2 * m) = if x < 2 then x + 2 * m - 2 else x - 2 := by
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have heq : x + (2 * m - 2) = (x - 2) + 2 * m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma subcubicCoord_step_le {m : ℕ} (hm : 3 ≤ m)
    {x y : Fin (2 * m) ⊕ (Fin m × Fin 6)} (hadj : (subcubicGadgetCycle m).Adj x y)
    (hne : s(x, y) ≠ s(Sum.inl ⟨1, by omega⟩, Sum.inl ⟨2, by omega⟩)) :
    subcubicCoord m y ≤ subcubicCoord m x + 1 := by
  have hmod_step : ∀ a b : ℕ, a < 2 * m → b < 2 * m →
      ((a + 1) % (2 * m) = b ∨ (b + 1) % (2 * m) = a) →
      ¬((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) →
      (b + (2 * m - 2)) % (2 * m) ≤ (a + (2 * m - 2)) % (2 * m) + 1 := by
    intro a b ha hb hstep hnot12
    rw [subcubicShift_eq hm ha, subcubicShift_eq hm hb]
    rcases hstep with h1 | h2
    · by_cases htop : a + 1 = 2 * m
      · have hb0 : b = 0 := by rw [← h1, htop, Nat.mod_self]
        split_ifs <;> omega
      · have hb1 : b = a + 1 := by rw [← h1, Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
    · by_cases htop : b + 1 = 2 * m
      · have ha0 : a = 0 := by rw [← h2, htop, Nat.mod_self]
        split_ifs <;> omega
      · have ha1 : a = b + 1 := by rw [← h2, Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
  cases x with
  | inl i =>
      cases y with
      | inl j =>
          rw [subcubicGadgetCycle_adj_inl_inl] at hadj
          dsimp [subcubicCoord]
          refine hmod_step i.val j.val i.isLt j.isLt hadj ?_
          rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
          · apply hne; congr 1
            · exact congrArg Sum.inl (Fin.ext hi)
            · exact congrArg Sum.inl (Fin.ext hj)
          · apply hne; rw [Sym2.eq_swap]; congr 1
            · exact congrArg Sum.inl (Fin.ext hj)
            · exact congrArg Sum.inl (Fin.ext hi)
      | inr q =>
          rcases q with ⟨r, k⟩
          rw [subcubicGadgetCycle_adj_inl_inr] at hadj
          dsimp [subcubicCoord]
          rcases hadj with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ <;> simp [hi]
  | inr p =>
      rcases p with ⟨r, k₁⟩
      cases y with
      | inl j =>
          rw [subcubicGadgetCycle_adj_inr_inl] at hadj
          dsimp [subcubicCoord]
          rcases hadj with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ <;> simp [hj]
      | inr q =>
          rcases q with ⟨r', k₂⟩
          rw [subcubicGadgetCycle_adj_inr_inr] at hadj
          rcases hadj with ⟨rfl, _⟩
          have hr : r.val < m := r.isLt
          dsimp [subcubicCoord]
          split_ifs with h1 h2 h2
          · omega
          · exact hmod_step (2 * r.val) (2 * r.val + 1) (by omega) (by omega)
              (Or.inl (Nat.mod_eq_of_lt (by omega))) (by omega)
          · exact hmod_step (2 * r.val + 1) (2 * r.val) (by omega) (by omega)
              (Or.inr (Nat.mod_eq_of_lt (by omega))) (by omega)
          · omega

private lemma subcubicCoord_walk_le {m : ℕ} (hm : 3 ≤ m) :
    ∀ {a b : Fin (2 * m) ⊕ (Fin m × Fin 6)} (q : (subcubicGadgetCycle m).Walk a b),
      s(Sum.inl ⟨1, by omega⟩, Sum.inl ⟨2, by omega⟩) ∉ q.edges →
      subcubicCoord m b ≤ subcubicCoord m a + q.length
  | _, _, .nil, _ => by simp
  | x, z, .cons hadj q, hnot => by
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
      have h1 := subcubicCoord_step_le hm hadj (Ne.symm hnot.1)
      have h2 := subcubicCoord_walk_le hm q hnot.2
      simp only [Walk.length_cons]
      omega

private lemma walk_exists_avoiding_edge {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {a b : V},
      p.IsTrail → s(a, b) ∈ p.edges →
      (∃ (q₁ : G.Walk u a) (q₂ : G.Walk b v),
        s(a, b) ∉ q₁.edges ∧ s(a, b) ∉ q₂.edges ∧ q₁.length + q₂.length + 1 = p.length) ∨
      (∃ (q₁ : G.Walk u b) (q₂ : G.Walk a v),
        s(a, b) ∉ q₁.edges ∧ s(a, b) ∉ q₂.edges ∧ q₁.length + q₂.length + 1 = p.length) := by
  intro u v p
  induction p with
  | nil => intro _ _ _ h; simp at h
  | @cons x y z hadj p ih =>
      intro a b htrail hmem
      simp only [Walk.edges_cons, List.mem_cons] at hmem
      have hnd := List.nodup_cons.mp (by simpa [Walk.edges_cons] using htrail.edges_nodup)
      rcases hmem with heq | hmem
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨Walk.nil, p, by simp, hnd.1, by simp⟩
        · exact Or.inr ⟨Walk.nil, p, by simp, by simpa [Sym2.eq_swap] using hnd.1, by simp⟩
      · have hxy_ne : s(a, b) ≠ s(x, y) := fun h ↦ hnd.1 (h ▸ hmem)
        rcases ih ⟨hnd.2⟩ hmem with
          ⟨q₁, q₂, hq₁, hq₂, hlen⟩ | ⟨q₁, q₂, hq₁, hq₂, hlen⟩
        · refine Or.inl ⟨Walk.cons hadj q₁, q₂, ?_, hq₂, by simp; omega⟩
          rw [Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨hxy_ne, hq₁⟩
        · refine Or.inr ⟨Walk.cons hadj q₁, q₂, ?_, hq₂, by simp; omega⟩
          rw [Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨hxy_ne, hq₁⟩

/-- For `m ≥ 3`, the maximum edge girth of `subcubicGadgetCycle m` is `2 * m`. -/
theorem maxEdgeGirth_subcubicGadgetCycle {m : ℕ} (hm : 3 ≤ m) :
    maxEdgeGirth (subcubicGadgetCycle m) = 2 * m := by
  have hm6 : 6 ≤ 2 * m := by omega
  let u₁ : Fin (2 * m) ⊕ (Fin m × Fin 6) := Sum.inl ⟨1, by omega⟩
  let u₂ : Fin (2 * m) ⊕ (Fin m × Fin 6) := Sum.inl ⟨2, by omega⟩
  have he₀ : s(u₁, u₂) ∈ (subcubicGadgetCycle m).edgeSet := by
    rw [mem_edgeSet, subcubicGadgetCycle_adj_inl_inl]
    dsimp [u₁, u₂]
    exact Or.inl (Nat.mod_eq_of_lt (by omega))
  have hle : maxEdgeGirth (subcubicGadgetCycle m) ≤ 2 * m := by
    rw [maxEdgeGirth_le_iff ⟨s(u₁, u₂), he₀⟩]
    intro e he
    obtain ⟨u, p, hp, hmem, hlen⟩ := subcubicGadgetCycle_every_edge_in_cycle hm he
    exact (edgeGirth_le_length_of_isCycle hp hmem).trans hlen
  have hge : 2 * m ≤ edgeGirth (subcubicGadgetCycle m) s(u₁, u₂) := by
    obtain ⟨u, p, hp, hmem, hlen⟩ :=
      exists_isCycle_of_not_isBridge he₀ (not_isBridge_subcubicGadgetCycle hm s(u₁, u₂))
    rw [← hlen]
    have hc1 : subcubicCoord m u₁ = 2 * m - 1 := by
      dsimp [subcubicCoord, u₁]; rw [subcubicShift_eq hm (by omega)]; split_ifs <;> omega
    have hc2 : subcubicCoord m u₂ = 0 := by
      dsimp [subcubicCoord, u₂]; rw [subcubicShift_eq hm (by omega)]; split_ifs <;> omega
    rcases walk_exists_avoiding_edge p hp.isTrail hmem with
      ⟨q₁, q₂, hq₁, hq₂, hsum⟩ | ⟨q₁, q₂, hq₁, hq₂, hsum⟩
    · have hnot_app : s(u₁, u₂) ∉ (q₂.append q₁).edges := by
        rw [Walk.edges_append, List.mem_append, not_or]; exact ⟨hq₂, hq₁⟩
      have hq := subcubicCoord_walk_le hm (q₂.append q₁) hnot_app
      rw [hc1, hc2, Walk.length_append] at hq
      omega
    · have hnot_app : s(u₁, u₂) ∉ (q₂.append q₁).reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append, not_or]
        exact ⟨hq₂, hq₁⟩
      have hq := subcubicCoord_walk_le hm (q₂.append q₁).reverse hnot_app
      rw [hc1, hc2, Walk.length_reverse, Walk.length_append] at hq
      omega
  exact le_antisymm hle (hge.trans (edgeGirth_le_maxEdgeGirth he₀))

private def gadgetFiveCycle {m : ℕ} (r : Fin m) :
    Finset (Fin (2 * m) ⊕ (Fin m × Fin 6)) :=
  {Sum.inl ⟨2 * r.val, by omega⟩, Sum.inl ⟨2 * r.val + 1, by omega⟩,
   Sum.inr (r, 0), Sum.inr (r, 1), Sum.inr (r, 2)}

private lemma gadgetFiveCycle_card {m : ℕ} (r : Fin m) :
    (gadgetFiveCycle r).card = 5 := by
  dsimp [gadgetFiveCycle]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Fin.ext_iff]

private lemma gadgetFiveCycle_at_most_one_exit {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    ∀ z ∈ gadgetFiveCycle r, ∀ y₁ ∉ gadgetFiveCycle r, ∀ y₂ ∉ gadgetFiveCycle r,
      (subcubicGadgetCycle m).Adj z y₁ → (subcubicGadgetCycle m).Adj z y₂ → y₁ = y₂ := by
  have hr : r.val < m := r.isLt
  intro z hz
  refine at_most_one_exit_of_two_adj_in_set
    (by rw [degree_subcubicGadgetCycle_eq_three hm z]) ?_
  dsimp [gadgetFiveCycle] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Sum.inl ⟨2 * r.val + 1, by omega⟩, Sum.inr (r, 0), by simp [gadgetFiveCycle],
      by simp [gadgetFiveCycle], ?_, Or.inl ⟨rfl, rfl⟩, by simp⟩
    rw [subcubicGadgetCycle_adj_inl_inl]; dsimp only; exact Or.inl (Nat.mod_eq_of_lt (by omega))
  · refine ⟨Sum.inl ⟨2 * r.val, by omega⟩, Sum.inr (r, 2), by simp [gadgetFiveCycle],
      by simp [gadgetFiveCycle], ?_, Or.inr ⟨rfl, rfl⟩, by simp⟩
    rw [subcubicGadgetCycle_adj_inl_inl]; dsimp only; exact Or.inr (Nat.mod_eq_of_lt (by omega))
  · exact ⟨Sum.inl ⟨2 * r.val, by omega⟩, Sum.inr (r, 1), by simp [gadgetFiveCycle],
      by simp [gadgetFiveCycle], Or.inl ⟨rfl, rfl⟩, ⟨rfl, by decide⟩, by simp⟩
  · exact ⟨Sum.inr (r, 0), Sum.inr (r, 2), by simp [gadgetFiveCycle],
      by simp [gadgetFiveCycle], ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, by simp⟩
  · exact ⟨Sum.inr (r, 1), Sum.inl ⟨2 * r.val + 1, by omega⟩, by simp [gadgetFiveCycle],
      by simp [gadgetFiveCycle], ⟨rfl, by decide⟩, Or.inr ⟨rfl, rfl⟩, by simp⟩

private lemma mod_pred_eq_of_succ_mod_eq {n a b : ℕ} (ha : a < n) (h : (a + 1) % n = b) :
    (b + n - 1) % n = a := by
  by_cases hlt : a + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    have hbn : b + n - 1 = n + a := by omega
    rw [hbn, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  · have han : a + 1 = n := by omega
    rw [han, Nat.mod_self] at h
    have hbn : b + n - 1 = a := by omega
    rw [hbn, Nat.mod_eq_of_lt ha]

private lemma ne_of_succ_mod_eq {n a b : ℕ} (hn : 2 ≤ n) (ha : a < n) (h : (a + 1) % n = b) :
    a ≠ b := by
  by_cases hlt : a + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have han : a + 1 = n := by omega
    rw [han, Nat.mod_self] at h; omega

private lemma gadget_subset_trap {m : ℕ} (hm : 3 ≤ m) (r : Fin m)
    {k₁ k₂ : Fin 6} {rem₀ : Finset (Sym2 (Fin (2 * m) ⊕ (Fin m × Fin 6)))}
    (hsubG : ∀ e ∈ rem₀, e ∈ (subcubicGadgetCycle m).edgeSet)
    (S6 : Finset (Fin 6)) (hS6card : S6.card ≤ 4)
    (hS6two : ∀ k ∈ S6, ∃ a b, a ∈ S6 ∧ b ∈ S6 ∧
      gadgetInternalAdj k a ∧ gadgetInternalAdj k b ∧ a ≠ b)
    (hk₁ : k₁ ∈ S6) (hk₂ : k₂ ∈ S6) :
    sabotageBlockerVal (Sum.inr (r, k₂)) {Sum.inr (r, k₁), Sum.inr (r, k₂)} rem₀ ≤ 6 := by
  classical
  let S : Finset (Fin (2 * m) ⊕ (Fin m × Fin 6)) := S6.image (fun k ↦ Sum.inr (r, k))
  have hvS : Sum.inr (r, k₂) ∈ S := Finset.mem_image_of_mem _ hk₂
  have hunion : ({Sum.inr (r, k₁), Sum.inr (r, k₂)} ∪ S) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ Or.inr hx⟩
    rintro ((rfl | rfl) | hx)
    · exact Finset.mem_image_of_mem _ hk₁
    · exact hvS
    · exact hx
  refine (sabotageVal_le_card_union_of_at_most_one_exit (fun z hz ↦ ?_) hsubG _ _ _ _
    le_rfl le_rfl hvS).2.trans ?_
  · refine at_most_one_exit_of_two_adj_in_set
      (by rw [degree_subcubicGadgetCycle_eq_three hm z]) ?_
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    obtain ⟨a, b, ha, hb, hka, hkb, hab⟩ := hS6two k hk
    exact ⟨Sum.inr (r, a), Sum.inr (r, b), Finset.mem_image_of_mem _ ha,
      Finset.mem_image_of_mem _ hb, ⟨rfl, hka⟩, ⟨rfl, hkb⟩,
      fun h ↦ hab (Prod.mk.inj (Sum.inr.inj h)).2⟩
  · rw [hunion]
    exact Finset.card_image_le.trans (hS6card.trans (by omega))

/-- For `m ≥ 3`, Blocker can trap Runner within at most `6` vertices on `subcubicGadgetCycle m`. -/
theorem sabotageNumber_subcubicGadgetCycle_le {m : ℕ} (hm : 3 ≤ m) :
    sabotageNumber (subcubicGadgetCycle m) ≤ 6 := by
  classical
  have hm6 : 6 ≤ 2 * m := by omega
  have hm0 : 0 < 2 * m := by omega
  have hne : (subcubicGadgetCycle m).edgeSet.Nonempty := by
    refine ⟨s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩), ?_⟩
    rw [mem_edgeSet, subcubicGadgetCycle_adj_inl_inl]
    dsimp only
    exact Or.inl (Nat.mod_eq_of_lt (by omega))
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty hne]
  intro u v hadj
  set rem₀ := (subcubicGadgetCycle m).edgeFinset.erase s(u, v)
  have hsubG : ∀ e ∈ rem₀, e ∈ (subcubicGadgetCycle m).edgeSet :=
    fun e he ↦ mem_edgeFinset.mp (Finset.mem_of_mem_erase he)
  have htrap_five (r : Fin m) (hu_in : u ∈ gadgetFiveCycle r) (hv_in : v ∈ gadgetFiveCycle r) :
      sabotageBlockerVal v {u, v} rem₀ ≤ 6 := by
    have hsub : ({u, v} ∪ gadgetFiveCycle r) ⊆ gadgetFiveCycle r := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx <;> assumption
    exact (sabotageVal_le_card_union_of_at_most_one_exit
      (gadgetFiveCycle_at_most_one_exit hm r) hsubG _ _ _ _ le_rfl le_rfl hv_in).2.trans
      ((Finset.card_le_card hsub).trans (by rw [gadgetFiveCycle_card]; omega))
  have hmem_five_inl (r : Fin m) (i : Fin (2 * m)) (k : Fin 6)
      (h : (i.val = 2 * r.val ∧ k = 0) ∨ (i.val = 2 * r.val + 1 ∧ k = 2)) :
      Sum.inl i ∈ gadgetFiveCycle r ∧ Sum.inr (r, k) ∈ gadgetFiveCycle r := by
    rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · rw [show i = ⟨2 * r.val, by omega⟩ from Fin.ext hi]; simp [gadgetFiveCycle]
    · rw [show i = ⟨2 * r.val + 1, by omega⟩ from Fin.ext hi]; simp [gadgetFiveCycle]
  cases u with
  | inl i =>
      cases v with
      | inl j =>
          rw [subcubicGadgetCycle_adj_inl_inl] at hadj
          have hij : Sum.inl i ≠ (Sum.inl j : Fin (2 * m) ⊕ (Fin m × Fin 6)) := by
            intro h; have hv := congrArg Fin.val (Sum.inl.inj h)
            rcases hadj with h1 | h1
            · exact ne_of_succ_mod_eq (by omega) i.isLt h1 hv
            · exact ne_of_succ_mod_eq (by omega) j.isLt h1 hv.symm
          rcases rem₀.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
          · rw [hempty, sabotageBlockerVal_empty, Finset.card_pair hij]; omega
          · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
            let r : Fin m := ⟨j.val / 2, by omega⟩
            let g : Fin (2 * m) ⊕ (Fin m × Fin 6) :=
              if j.val % 2 = 0 then Sum.inr (r, 0) else Sum.inr (r, 2)
            let w_other : Fin (2 * m) :=
              if (j.val + 1) % (2 * m) = i.val then
                ⟨(j.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ hm0⟩
              else ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ hm0⟩
            let e_del := if s(Sum.inl j, Sum.inl w_other) ∈ rem₀ then
              s(Sum.inl j, Sum.inl w_other) else e₀
            have he_del : e_del ∈ rem₀ := by
              dsimp [e_del]; split_ifs with h <;> assumption
            refine ⟨e_del, he_del, sabotageRunnerVal_le_iff.mpr ⟨?_, ?_⟩⟩
            · rw [Finset.card_pair hij]; omega
            · intro z _ hmem
              have hzj : (subcubicGadgetCycle m).Adj (Sum.inl j) z :=
                (subcubicGadgetCycle m).mem_edgeSet.mp
                  (hsubG _ (Finset.mem_of_mem_erase hmem))
              have hzg : z = g := by
                cases z with
                | inl k =>
                    rw [subcubicGadgetCycle_adj_inl_inl] at hzj
                    have hki : k ≠ i := fun h ↦ by
                      subst h
                      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 Sym2.eq_swap
                    have hkw : k ≠ w_other := by
                      intro h; subst h
                      dsimp [e_del] at hmem
                      split_ifs at hmem with hw
                      · exact (Finset.mem_erase.mp hmem).1 rfl
                      · exact hw (Finset.mem_of_mem_erase hmem)
                    dsimp [w_other] at hkw; split_ifs at hkw with h1
                    · rcases hzj with h2 | h2
                      · exact absurd (Fin.ext (h2.symm.trans h1)) hki
                      · exact absurd (Fin.ext (mod_pred_eq_of_succ_mod_eq k.isLt h2).symm) hkw
                    · rcases hzj with h2 | h2
                      · exact absurd (Fin.ext h2.symm) hkw
                      · have hi' : (i.val + 1) % (2 * m) = j.val :=
                          hadj.resolve_right h1
                        exact absurd (Fin.ext ((mod_pred_eq_of_succ_mod_eq k.isLt h2).symm.trans
                          (mod_pred_eq_of_succ_mod_eq i.isLt hi'))) hki
                | inr q =>
                    rcases q with ⟨r', k'⟩
                    rw [subcubicGadgetCycle_adj_inl_inr] at hzj
                    dsimp [g, r]
                    by_cases hev : j.val % 2 = 0
                    · simp only [hev, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
                      rcases hzj with ⟨hj0, rfl⟩ | ⟨hj1, rfl⟩
                      · exact ⟨Fin.ext (by dsimp [r]; omega), rfl⟩
                      · omega
                    · simp only [hev, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
                      rcases hzj with ⟨hj0, rfl⟩ | ⟨hj1, rfl⟩
                      · omega
                      · exact ⟨Fin.ext (by dsimp [r]; omega), rfl⟩
              subst hzg
              have hj_in : Sum.inl j ∈ gadgetFiveCycle r := by
                by_cases hev : j.val % 2 = 0
                · rw [show j = ⟨2 * r.val, by omega⟩ from Fin.ext (by dsimp [r]; omega)]
                  simp [gadgetFiveCycle]
                · rw [show j = ⟨2 * r.val + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega)]
                  simp [gadgetFiveCycle]
              have hg_in : g ∈ gadgetFiveCycle r := by
                dsimp [gadgetFiveCycle, g]; split_ifs <;> simp
              have hcard6 : (insert g {Sum.inl i, Sum.inl j} ∪ gadgetFiveCycle r).card ≤ 6 := by
                have hsub : insert g {Sum.inl i, Sum.inl j} ∪ gadgetFiveCycle r ⊆
                    insert (Sum.inl i) (gadgetFiveCycle r) := by
                  intro x hx
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with (rfl | rfl | rfl) | hx
                  · exact Or.inr hg_in
                  · exact Or.inl rfl
                  · exact Or.inr hj_in
                  · exact Or.inr hx
                exact (Finset.card_le_card hsub).trans
                  ((Finset.card_insert_le _ _).trans (by rw [gadgetFiveCycle_card]))
              exact (sabotageVal_le_card_union_of_at_most_one_exit
                (gadgetFiveCycle_at_most_one_exit hm r) hsubG _ g _ _ le_rfl
                ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans le_rfl))
                hg_in).2.trans hcard6
      | inr q =>
          rcases q with ⟨r, k⟩
          exact htrap_five r (hmem_five_inl r i k hadj).1 (hmem_five_inl r i k hadj).2
  | inr p =>
      cases v with
      | inl j =>
          rcases p with ⟨r, k₁⟩
          exact htrap_five r (hmem_five_inl r j k₁ hadj).2 (hmem_five_inl r j k₁ hadj).1
      | inr q =>
          rcases p with ⟨r, k₁⟩; rcases q with ⟨r', k₂⟩; rcases hadj with ⟨rfl, hk⟩
          fin_cases k₁ <;> fin_cases k₂ <;> dsimp only <;> simp [gadgetInternalAdj] at hk
          all_goals first
          | exact gadget_subset_trap hm r hsubG {0, 1, 3, 4} (by decide) (by decide)
              (by decide) (by decide)
          | exact gadget_subset_trap hm r hsubG {1, 2, 4, 5} (by decide) (by decide)
              (by decide) (by decide)
          | exact gadget_subset_trap hm r hsubG {3, 4, 5} (by decide) (by decide)
              (by decide) (by decide)

/-- For every `m ≥ 4`, the cubic bridgeless graph $G_m$ (`subcubicGadgetCycle m`) satisfies
$g^\ast(G_m) - \mathrm{sab}(G_m) \ge 2m - 6$. -/
theorem maxEdgeGirth_subcubicGadgetCycle_sub_sabotageNumber_ge {m : ℕ} (hm : 4 ≤ m) :
    2 * m - 6 ≤
      maxEdgeGirth (subcubicGadgetCycle m) - sabotageNumber (subcubicGadgetCycle m) := by
  have := maxEdgeGirth_subcubicGadgetCycle (by omega : 3 ≤ m)
  have := sabotageNumber_subcubicGadgetCycle_le (by omega : 3 ≤ m); omega

end SubcubicGadgetCycle

end Papers.arxiv_2606_27120
