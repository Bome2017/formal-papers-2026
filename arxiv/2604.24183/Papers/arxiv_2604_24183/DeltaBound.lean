module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Jin, Yuping Gao, "Conflict-free
   chromatic index of bipartite graphs", arXiv:2604.24183, https://arxiv.org/abs/2604.24183.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ConflictFreeBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2604_24183.BipartiteBounds
public import Papers.arxiv_2604_24183.TreeCharacterization
import PaperLib.Combinatorics.SimpleGraph.Brooks
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Maximum-Degree Bound, Cycles, Cliques, and Complete-Bipartite Tightness

This module formalizes the remaining results of Section 1 (`\label{sec:introduction}`) of Jin and
Gao (`arXiv:2604.24183`) under standard Lean axioms:

1. **Complete-graph and cycle lemmas** (`\label{lem:complete-delta}`, `\label{lem:cycle}`):
   $\chi'_{\mathrm{CF}}(K_n) \le \lceil \log_2(n - 1) \rceil + 1$ for all $n \ge 2$, and
   $\chi'_{\mathrm{CF}}(C_n) = 2$ for all $n \ge 3$.
2. **Logarithmic maximum-degree bound** (`\label{thm:Delta}`):
   for every finite simple graph $G$ without isolated vertices,
   $\chi'_{\mathrm{CF}}(G) \le 2 \lceil \log_2 \Delta(G) \rceil + 1$, deduced componentwise by
   combining Brooks' theorem (`SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree`) with
   `thm_general_bound`, `lem_complete_delta`, and `lem_cycle`, together with real-logarithm
   (`Real.logb 2`) ceiling formulations on nonempty graphs.
3. **Complete bipartite tightness** ($K_{n,m}$ for $\min\{n, m\} \ge 3$):
   exact evaluations $\chi'_{\mathrm{sCF}}(K_{n,m}) = 2$ and $\chi'_{\mathrm{CF}}(K_{n,m}) = 3$ for
   all $n, m \ge 3$, establishing sharpness of `thm_bipartite`, `conj_bipartite`, and
   `thm_general_bound` on non-degenerate bipartite graphs.

## Main declarations

- `Papers.arxiv_2604_24183.lem_complete_delta` and
  `Papers.arxiv_2604_24183.conflictFreeChromaticIndex_completeGraph_le_clog`:
  $\chi'_{\mathrm{CF}}(K_n) \le \lceil \log_2(n - 1) \rceil + 1$ for $n \ge 2$.
- `Papers.arxiv_2604_24183.lem_cycle`:
  $\chi'_{\mathrm{CF}}(C_n) = 2$ for $n \ge 3$.
- `Papers.arxiv_2604_24183.thm_Delta`:
  $\chi'_{\mathrm{CF}}(G) \le 2 \lceil \log_2 \Delta(G) \rceil + 1$ for finite simple graphs
  without isolated vertices.
- `Papers.arxiv_2604_24183.two_le_chromaticNumber_toNat_of_hasNoIsolatedVertices`,
  `Papers.arxiv_2604_24183.thm_general_bound_logb`, and
  `Papers.arxiv_2604_24183.thm_Delta_logb`:
  strictly positive argument bounds and `Real.logb 2` ceiling formulations on nonempty graphs.
- `Papers.arxiv_2604_24183.hasNoIsolatedVertices_completeBipartiteGraph`,
  `Papers.arxiv_2604_24183.not_isConflictFreeEdgeColorable_completeBipartiteGraph_two`,
  `Papers.arxiv_2604_24183.conflictFreeChromaticIndex_completeBipartiteGraph`,
  `Papers.arxiv_2604_24183.subgraphConflictFreeChromaticIndex_completeBipartiteGraph`, and
  `Papers.arxiv_2604_24183.completeBipartiteGraph_fin_three_tightness`:
  exact values $\chi'_{\mathrm{sCF}}(K_{n,m}) = 2$ and $\chi'_{\mathrm{CF}}(K_{n,m}) = 3$ for
  $n, m \ge 3$, with explicit specialization to $K_{3,3}$.

## Source correspondence

- `arxiv.tex`: complete-bipartite tightness remarks (lines 110 and
  131–132), Corollary `\label{thm:Delta}` and Brooks-theorem reduction (lines 139–144), Lemma
  `\label{lem:complete-delta}` (lines 146–149), and Lemma `\label{lem:cycle}` (lines 151–154).
-/

public section

namespace Papers.arxiv_2604_24183

open SimpleGraph

/-! ### 1. Complete Graphs and Cycle Graphs -/

section CliquesAndCycles

variable {V : Type*}

/-- Logarithmic upper bound on the conflict-free chromatic index of complete graphs
(`\label{lem:complete-delta}`): for all $n \ge 2$,
$\chi'_{\mathrm{CF}}(K_n) \le \lceil \log_2(n - 1) \rceil + 1$. -/
theorem lem_complete_delta {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).conflictFreeChromaticIndex ≤ (Nat.clog 2 (n - 1) + 1 : ℕ) :=
  conflictFreeChromaticIndex_top_le_clog hn

/-- Universe-polymorphic complete-graph upper bound on an arbitrary finite vertex type `V` with
`2 ≤ Fintype.card V`. -/
theorem conflictFreeChromaticIndex_completeGraph_le_clog [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    (completeGraph V).conflictFreeChromaticIndex ≤
      (Nat.clog 2 (Fintype.card V - 1) + 1 : ℕ) := by
  rw [(Iso.completeGraph (Fintype.equivFin V)).conflictFreeChromaticIndex_eq]
  exact lem_complete_delta hV

/-- Exact conflict-free chromatic index of cycle graphs (`\label{lem:cycle}`): for all $n \ge 3$,
$\chi'_{\mathrm{CF}}(C_n) = 2$. -/
theorem lem_cycle {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).conflictFreeChromaticIndex = 2 :=
  conflictFreeChromaticIndex_cycleGraph hn

end CliquesAndCycles

/-! ### 2. Maximum-Degree Upper Bound via Brooks' Theorem -/

section MaxDegreeBound

variable {V : Type*}

/-- If a connected finite simple graph `H` of maximum degree at most `k` contains a
`(k + 1)`-clique, then `H` is the complete graph on `k + 1` vertices. -/
private theorem eq_completeGraph_of_connected_of_not_cliqueFree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) {k : ℕ}
    (hdeg : H.maxDegree ≤ k) (hnot : ¬ H.CliqueFree (k + 1)) :
    Fintype.card W = k + 1 ∧ H = completeGraph W := by
  classical
  have hex : ∃ S : Finset W, H.IsNClique (k + 1) S := by
    by_contra hnone
    push Not at hnone
    exact hnot fun S hS ↦ hnone S hS
  obtain ⟨S, hS⟩ := hex
  have hclosed : ∀ ⦃u w : W⦄, u ∈ S → H.Adj u w → w ∈ S := by
    intro u w hu hadj
    have hsub : S.erase u ⊆ H.neighborFinset u := by
      intro z hz
      obtain ⟨hzu, hzS⟩ := Finset.mem_erase.mp hz
      exact (H.mem_neighborFinset u z).mpr (hS.1 hu hzS hzu.symm)
    have hcard_le : (H.neighborFinset u).card ≤ (S.erase u).card := by
      rw [H.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, hS.2,
        Nat.add_sub_cancel]
      exact (H.degree_le_maxDegree u).trans hdeg
    have heq : S.erase u = H.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    have hw_mem : w ∈ S.erase u := by
      rw [heq]
      exact (H.mem_neighborFinset u w).mpr hadj
    exact Finset.mem_of_mem_erase hw_mem
  have hreach_mem : ∀ {u z : W}, u ∈ S → H.Reachable u z → z ∈ S := by
    intro u z hu ⟨p⟩
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hclosed hu hadj)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS.2]; omega)
  obtain ⟨u₀, hu₀⟩ := hS_ne
  have hS_univ : S = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun z ↦ hreach_mem hu₀ (hconn u₀ z)
  refine ⟨by rw [← Finset.card_univ, ← hS_univ, hS.2], ?_⟩
  ext x y
  simp only [top_adj]
  refine ⟨H.ne_of_adj, fun hxy ↦ hS.1 ?_ ?_ hxy⟩ <;> simp [hS_univ]

private lemma one_le_maxDegree_of_hasNoIsolatedVertices {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hiso : H.HasNoIsolatedVertices) :
    1 ≤ H.maxDegree := by
  obtain ⟨u⟩ := ‹Nonempty W›
  obtain ⟨v, huv⟩ := hiso u
  have hpos : 0 < H.degree u := by
    rw [← H.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr huv⟩
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (H.degree_le_maxDegree u))

private lemma hasNoIsolatedVertices_toSimpleGraph {G : SimpleGraph V}
    (hiso : G.HasNoIsolatedVertices) (c : G.ConnectedComponent) :
    c.toSimpleGraph.HasNoIsolatedVertices := by
  intro u
  obtain ⟨v, huv⟩ := hiso u.1
  have hu : G.connectedComponentMk u.1 = c := u.2
  have hv : G.connectedComponentMk v = c :=
    (ConnectedComponent.sound huv.symm.reachable).trans hu
  exact ⟨⟨v, hv⟩, huv⟩

/-- Connected case of Corollary `\label{thm:Delta}`: every connected finite simple graph `H`
without isolated vertices satisfies
$\chi'_{\mathrm{CF}}(H) \le 2 \lceil \log_2 \Delta(H) \rceil + 1$. -/
private theorem conflictFreeChromaticIndex_le_two_mul_clog_maxDegree_of_connected
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hiso : H.HasNoIsolatedVertices) :
    H.conflictFreeChromaticIndex ≤ (2 * Nat.clog 2 H.maxDegree + 1 : ℕ) := by
  let _ : Nonempty W := hconn.nonempty
  have hmax1 : 1 ≤ H.maxDegree := one_le_maxDegree_of_hasNoIsolatedVertices hiso
  by_cases hd1 : H.maxDegree = 1
  · obtain ⟨u⟩ := ‹Nonempty W›
    obtain ⟨v, huv⟩ := hiso u
    have hnot_cf : ¬ H.CliqueFree 2 := by
      classical
      intro hcf
      refine hcf {u, v} ⟨?_, Finset.card_pair huv.ne⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact huv
      · exact huv.symm
      · exact False.elim (hxy rfl)
    obtain ⟨hcard, htop⟩ :=
      eq_completeGraph_of_connected_of_not_cliqueFree hconn hd1.le hnot_cf
    have hle : H.conflictFreeChromaticIndex ≤ (Nat.clog 2 (Fintype.card W - 1) + 1 : ℕ) := by
      rw [htop]
      exact conflictFreeChromaticIndex_completeGraph_le_clog (by omega)
    rw [hcard] at hle
    rw [hd1]
    exact hle.trans (by decide)
  · by_cases hd2 : H.maxDegree = 2
    · have hdeg2 : ∀ w : W, H.degree w ≤ 2 :=
        fun w ↦ (H.degree_le_maxDegree w).trans hd2.le
      have hrhs : (2 * Nat.clog 2 H.maxDegree + 1 : ℕ) = 3 := by
        rw [hd2]
        decide
      rw [hrhs]
      rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with
          hpath | ⟨hc3, hcyc⟩
      · obtain ⟨f⟩ := hpath
        have hbip : H.IsBipartite := by
          obtain ⟨φ⟩ := IsBipartite.pathGraph (Fintype.card W)
          exact ⟨φ.comp f.toHom⟩
        exact (thm_bipartite hbip hiso).2
      · obtain ⟨f⟩ := hcyc
        rw [f.conflictFreeChromaticIndex_eq, lem_cycle hc3]
        exact_mod_cast (by decide : 2 ≤ 3)
    · have hd3 : 3 ≤ H.maxDegree := by omega
      by_cases hcf : H.CliqueFree (H.maxDegree + 1)
      · have hcol : H.Colorable H.maxDegree :=
          H.colorable_of_maxDegree_le_of_cliqueFree hd3 le_rfl hcf
        have hchi_le : H.chromaticNumber.toNat ≤ H.maxDegree := by
          have hne_top : H.chromaticNumber ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top H.maxDegree) hcol.chromaticNumber_le
          exact Nat.cast_le.mp ((ENat.natCast_toNat hne_top).trans_le hcol.chromaticNumber_le)
        have hmono :
            (2 * Nat.clog 2 H.chromaticNumber.toNat + 1 : ℕ) ≤
              (2 * Nat.clog 2 H.maxDegree + 1 : ℕ) := by
          have hclog := Nat.clog_mono_right 2 hchi_le
          omega
        exact (thm_general_bound hiso).2.trans (Nat.cast_le.mpr hmono)
      · obtain ⟨hcard, htop⟩ :=
          eq_completeGraph_of_connected_of_not_cliqueFree hconn le_rfl hcf
        have hle : H.conflictFreeChromaticIndex ≤ (Nat.clog 2 (Fintype.card W - 1) + 1 : ℕ) := by
          rw [htop]
          exact conflictFreeChromaticIndex_completeGraph_le_clog (by omega)
        rw [hcard, Nat.add_sub_cancel] at hle
        exact hle.trans (Nat.cast_le.mpr (by omega))

/-- Maximum degree of a connected component never exceeds the maximum degree of the ambient finite
simple graph. -/
private theorem maxDegree_toSimpleGraph_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [Fintype c] [DecidableRel c.toSimpleGraph.Adj] :
    c.toSimpleGraph.maxDegree ≤ G.maxDegree := by
  refine c.toSimpleGraph.maxDegree_le_of_forall_degree_le G.maxDegree fun u ↦ ?_
  classical
  have hinj :
      Set.InjOn (Subtype.val : c → V) (c.toSimpleGraph.neighborFinset u : Set c) :=
    fun _ _ _ _ h ↦ Subtype.ext h
  have hmaps :
      Set.MapsTo (Subtype.val : c → V)
        (c.toSimpleGraph.neighborFinset u : Set c)
        (G.neighborFinset u.1 : Set V) := by
    intro w hw
    have hadj : G.Adj u.1 w.1 :=
      (c.toSimpleGraph.mem_neighborFinset u w).mp (Finset.mem_coe.mp hw)
    exact Finset.mem_coe.mpr ((G.mem_neighborFinset u.1 w.1).mpr hadj)
  have hdeg_le : c.toSimpleGraph.degree u ≤ G.degree u.1 := by
    rw [← c.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val hmaps hinj
  exact hdeg_le.trans (G.degree_le_maxDegree u.1)

/-- Logarithmic maximum-degree bound on the conflict-free chromatic index (`\label{thm:Delta}`):
every finite simple graph `G` without isolated vertices satisfies
$\chi'_{\mathrm{CF}}(G) \le 2 \lceil \log_2 \Delta(G) \rceil + 1$. -/
theorem thm_Delta [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hiso : G.HasNoIsolatedVertices) :
    G.conflictFreeChromaticIndex ≤ (2 * Nat.clog 2 G.maxDegree + 1 : ℕ) := by
  refine G.conflictFreeChromaticIndex_le_of_forall_connectedComponent fun c ↦ ?_
  classical
  have hc_bound :=
    conflictFreeChromaticIndex_le_two_mul_clog_maxDegree_of_connected
      c.connected_toSimpleGraph (hasNoIsolatedVertices_toSimpleGraph hiso c)
  have hmax_le : c.toSimpleGraph.maxDegree ≤ G.maxDegree := maxDegree_toSimpleGraph_le c
  have hmono :
      (2 * Nat.clog 2 c.toSimpleGraph.maxDegree + 1 : ℕ) ≤
        (2 * Nat.clog 2 G.maxDegree + 1 : ℕ) := by
    have hclog := Nat.clog_mono_right 2 hmax_le
    omega
  exact hc_bound.trans (Nat.cast_le.mpr hmono)

/-! ### 3. Non-Degeneracy of Logarithmic Arguments and `Real.logb 2` Formulations -/

/-- Every nonempty finite graph without isolated vertices has finite chromatic number at least `2`,
confirming that `G.chromaticNumber.toNat` avoids `0` and `1`. -/
theorem two_le_chromaticNumber_toNat_of_hasNoIsolatedVertices [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : G.HasNoIsolatedVertices) :
    G.chromaticNumber ≠ ⊤ ∧ 2 ≤ G.chromaticNumber.toNat := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) G.chromaticNumber_le_card
  refine ⟨hne_top, ?_⟩
  by_contra hlt
  have hle1 : G.chromaticNumber ≤ (1 : ℕ) := by
    rw [← ENat.natCast_toNat hne_top]
    exact Nat.cast_le.mpr (by omega)
  have hbot : G = ⊥ := G.colorable_one_iff.mp (G.chromaticNumber_le_iff_colorable.mp hle1)
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, huv⟩ := hiso u
  exact (bot_adj u v).mp (hbot ▸ huv)

/-- Real base-$2$ logarithm ceiling formulation of `thm_general_bound` on nonempty finite simple
graphs without isolated vertices. -/
theorem thm_general_bound_logb [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : G.HasNoIsolatedVertices) :
    2 ≤ G.chromaticNumber.toNat ∧
      G.subgraphConflictFreeChromaticIndex ≤
        (2 * ⌈Real.logb 2 (G.chromaticNumber.toNat : ℝ)⌉₊ : ℕ) ∧
      G.conflictFreeChromaticIndex ≤
        (2 * ⌈Real.logb 2 (G.chromaticNumber.toNat : ℝ)⌉₊ + 1 : ℕ) := by
  have hceil : ⌈Real.logb 2 (G.chromaticNumber.toNat : ℝ)⌉₊ =
      Nat.clog 2 G.chromaticNumber.toNat := by
    simpa using Real.natCeil_logb_natCast 2 G.chromaticNumber.toNat
  rw [hceil]
  exact ⟨(two_le_chromaticNumber_toNat_of_hasNoIsolatedVertices hiso).2,
    thm_general_bound hiso⟩

/-- Real base-$2$ logarithm ceiling formulation of `thm_Delta` on nonempty finite simple graphs
without isolated vertices. -/
theorem thm_Delta_logb [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hiso : G.HasNoIsolatedVertices) :
    1 ≤ G.maxDegree ∧
      G.conflictFreeChromaticIndex ≤ (2 * ⌈Real.logb 2 (G.maxDegree : ℝ)⌉₊ + 1 : ℕ) := by
  have hceil : ⌈Real.logb 2 (G.maxDegree : ℝ)⌉₊ = Nat.clog 2 G.maxDegree := by
    simpa using Real.natCeil_logb_natCast 2 G.maxDegree
  rw [hceil]
  exact ⟨one_le_maxDegree_of_hasNoIsolatedVertices hiso, thm_Delta hiso⟩

end MaxDegreeBound

/-! ### 4. Tightness on Complete Bipartite Graphs $K_{n,m}$ ($\min\{n, m\} \ge 3$) -/

section CompleteBipartiteTightness

/-- Complete bipartite graphs `completeBipartiteGraph α β` with nonempty parts have no isolated
vertices. -/
theorem hasNoIsolatedVertices_completeBipartiteGraph (α β : Type*) [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).HasNoIsolatedVertices := by
  rintro (a | b)
  · obtain ⟨b₀⟩ := ‹Nonempty β›
    exact ⟨Sum.inr b₀, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    exact ⟨Sum.inl a₀, Or.inr ⟨rfl, rfl⟩⟩

private theorem degree_completeBipartiteGraph_inl (n m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin m)).Adj] (x : Fin n) :
    (completeBipartiteGraph (Fin n) (Fin m)).degree (Sum.inl x) = m := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph (Fin n) (Fin m)).neighborFinset (Sum.inl x) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z
    rcases z with a | b <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
  rw [hset, Finset.card_map, Finset.card_fin]

private theorem degree_completeBipartiteGraph_inr (n m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin m)).Adj] (y : Fin m) :
    (completeBipartiteGraph (Fin n) (Fin m)).degree (Sum.inr y) = n := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph (Fin n) (Fin m)).neighborFinset (Sum.inr y) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z
    rcases z with a | b <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
  rw [hset, Finset.card_map, Finset.card_fin]

private theorem edgeSubsetDegree_completeBipartite_inl {n m : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin m)).Adj]
    {F : Finset (Sym2 (Fin n ⊕ Fin m))}
    (hF : F ⊆ (completeBipartiteGraph (Fin n) (Fin m)).edgeFinset) (x : Fin n) :
    edgeSubsetDegree F (Sum.inl x) =
      (Finset.univ.filter fun y : Fin m ↦ s(Sum.inl x, Sum.inr y) ∈ F).card := by
  rw [edgeSubsetDegree_apply]
  have hset : F.filter (Sum.inl x ∈ ·) =
      (Finset.univ.filter fun y : Fin m ↦ s(Sum.inl x, Sum.inr y) ∈ F).map
        ⟨fun y ↦ s(Sum.inl x, Sum.inr y), fun y₁ y₂ h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, hy⟩ | ⟨hl, _⟩
          · exact Sum.inr_injective hy
          · exact False.elim (Sum.inl_ne_inr hl)⟩ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨heF, hx⟩ ↦ ?_, fun ⟨y, hyF, hy_eq⟩ ↦ ?_⟩
    · have hadj := (completeBipartiteGraph (Fin n) (Fin m)).mem_edgeFinset.mp (hF heF)
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx
      have hxz : (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inl x) z := hadj
      rcases z with a | y
      · simp [completeBipartiteGraph] at hxz
      · exact ⟨y, heF, rfl⟩
    · subst hy_eq
      exact ⟨hyF, Sym2.mem_mk_left _ _⟩
  rw [hset, Finset.card_map]

private theorem edgeSubsetDegree_completeBipartite_inr {n m : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin m)).Adj]
    {F : Finset (Sym2 (Fin n ⊕ Fin m))}
    (hF : F ⊆ (completeBipartiteGraph (Fin n) (Fin m)).edgeFinset) (y : Fin m) :
    edgeSubsetDegree F (Sum.inr y) =
      (Finset.univ.filter fun x : Fin n ↦ s(Sum.inl x, Sum.inr y) ∈ F).card := by
  rw [edgeSubsetDegree_apply]
  have hset : F.filter (Sum.inr y ∈ ·) =
      (Finset.univ.filter fun x : Fin n ↦ s(Sum.inl x, Sum.inr y) ∈ F).map
        ⟨fun x ↦ s(Sum.inl x, Sum.inr y), fun x₁ x₂ h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨hl, _⟩
          · exact Sum.inl_injective hx
          · exact False.elim (Sum.inl_ne_inr hl)⟩ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨heF, hy⟩ ↦ ?_, fun ⟨x, hxF, hx_eq⟩ ↦ ?_⟩
    · have hadj := (completeBipartiteGraph (Fin n) (Fin m)).mem_edgeFinset.mp (hF heF)
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hy
      have hyz : (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inr y) z := hadj
      rcases z with x | b
      · exact ⟨x, by simpa [Sym2.eq_swap] using heF, Sym2.eq_swap⟩
      · simp [completeBipartiteGraph] at hyz
    · subst hx_eq
      exact ⟨hxF, Sym2.mem_mk_right _ _⟩
  rw [hset, Finset.card_map]

private def rowCount {n m : ℕ} (P : Fin n → Fin m → Prop) [DecidableRel P] (x : Fin n) : ℕ :=
  (Finset.univ.filter (P x)).card

private def colCount {n m : ℕ} (P : Fin n → Fin m → Prop) [DecidableRel P] (y : Fin m) : ℕ :=
  (Finset.univ.filter (fun x ↦ P x y)).card

private def BipartiteTwoColorSpec (n m : ℕ) (P : Fin n → Fin m → Prop) [DecidableRel P] : Prop :=
  ∀ (x : Fin n) (y : Fin m),
    (P x y → rowCount P x + colCount P y = 2 ∨ (m - rowCount P x) + (n - colCount P y) = 1) ∧
    (¬ P x y → rowCount P x + colCount P y = 1 ∨ (m - rowCount P x) + (n - colCount P y) = 2)

private theorem bipartiteTwoColorSpec_transpose {n m : ℕ} {P : Fin n → Fin m → Prop}
    [DecidableRel P] (h : BipartiteTwoColorSpec n m P) :
    BipartiteTwoColorSpec m n (fun y x ↦ P x y) := by
  intro y x
  obtain ⟨h1, h2⟩ := h x y
  have hr : rowCount (fun y' x' ↦ P x' y') y = colCount P y := rfl
  have hc : colCount (fun y' x' ↦ P x' y') x = rowCount P x := rfl
  rw [hr, hc]
  exact ⟨fun hp ↦ by have r := h1 hp; omega, fun hnp ↦ by have r := h2 hnp; omega⟩

private theorem rowCount_compl {n m : ℕ} (P : Fin n → Fin m → Prop) [DecidableRel P] (x : Fin n) :
    rowCount (fun x' y' ↦ ¬ P x' y') x + rowCount P x = m := by
  dsimp only [rowCount]
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_fin]

private theorem colCount_compl {n m : ℕ} (P : Fin n → Fin m → Prop) [DecidableRel P] (y : Fin m) :
    colCount (fun x' y' ↦ ¬ P x' y') y + colCount P y = n := by
  dsimp only [colCount]
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_fin]

private theorem bipartiteTwoColorSpec_compl {n m : ℕ} {P : Fin n → Fin m → Prop}
    [DecidableRel P] (h : BipartiteTwoColorSpec n m P) :
    BipartiteTwoColorSpec n m (fun x y ↦ ¬ P x y) := by
  intro x y
  have hr := rowCount_compl P x
  have hc := colCount_compl P y
  obtain ⟨h1, h2⟩ := h x y
  refine ⟨fun hnp ↦ ?_, fun hnn ↦ ?_⟩
  · have r := h2 hnp
    omega
  · have hp : P x y := Decidable.of_not_not hnn
    have r := h1 hp
    omega

private theorem bipartiteTwoColorSpec_row_ne_zero {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {P : Fin n → Fin m → Prop} [DecidableRel P] (h : BipartiteTwoColorSpec n m P)
    (x₀ : Fin n) : rowCount P x₀ ≠ 0 := by
  intro ha0
  have hx₀_not : ∀ y : Fin m, ¬ P x₀ y := fun y hp ↦ by
    have hpos : 0 < rowCount P x₀ :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hp⟩⟩
    omega
  have hb_eq_one : ∀ y : Fin m, colCount P y = 1 := fun y ↦ by
    have hnot_mem : x₀ ∉ Finset.univ.filter (fun x ↦ P x y) := by
      simp [hx₀_not y]
    have hb_lt : colCount P y < n := by
      have hlt := Finset.card_lt_card
        (ssubset_iff_subset_not_subset.mpr ⟨Finset.subset_univ _,
          fun hall ↦ hnot_mem (hall (Finset.mem_univ x₀))⟩)
      rwa [Finset.card_fin] at hlt
    have hc := (h x₀ y).2 (hx₀_not y)
    rw [ha0] at hc
    omega
  let y₀ : Fin m := ⟨0, by omega⟩
  let y₁ : Fin m := ⟨1, by omega⟩
  have hy_ne : y₀ ≠ y₁ := fun heq ↦ by
    have hv := congrArg Fin.val heq
    simp [y₀, y₁] at hv
  obtain ⟨x₁, hx₁_mem⟩ := (Finset.card_pos (s := Finset.univ.filter (fun x ↦ P x y₀))).mp (by
    change 0 < colCount P y₀
    rw [hb_eq_one y₀]
    omega)
  have hx₁y₀ : P x₁ y₀ := (Finset.mem_filter.mp hx₁_mem).2
  have ha₁_le : rowCount P x₁ ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have ha₁_eq_one : rowCount P x₁ = 1 := by
    have hc := (h x₁ y₀).1 hx₁y₀
    rw [hb_eq_one y₀] at hc
    omega
  have hx₁y₁_not : ¬ P x₁ y₁ := fun hp₁ ↦ by
    have hsub : ({y₀, y₁} : Finset (Fin m)) ⊆ Finset.univ.filter (P x₁) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁y₀⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩
    have h2 : 2 ≤ rowCount P x₁ := by
      simpa [rowCount, Finset.card_pair hy_ne] using Finset.card_le_card hsub
    omega
  have hc₁ := (h x₁ y₁).2 hx₁y₁_not
  rw [ha₁_eq_one, hb_eq_one y₁] at hc₁
  omega

/-- No complete bipartite graph $K_{n,m}$ with $n \ge 3$ and $m \ge 3$ is $2$-conflict-free
edge-colorable. -/
theorem not_isConflictFreeEdgeColorable_completeBipartiteGraph_two {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ¬ (completeBipartiteGraph (Fin n) (Fin m)).IsConflictFreeEdgeColorable 2 := by
  classical
  rw [isConflictFreeEdgeColorable_two_iff_exists_finset]
  rintro ⟨F, hF, hcond⟩
  let P : Fin n → Fin m → Prop := fun x y ↦ s(Sum.inl x, Sum.inr y) ∈ F
  have hspec : BipartiteTwoColorSpec n m P := by
    intro x y
    obtain ⟨h1, h2⟩ := hcond (Sum.inl x) (Sum.inr y) (Or.inl ⟨rfl, rfl⟩)
    rw [edgeSubsetDegree_completeBipartite_inl hF x,
      edgeSubsetDegree_completeBipartite_inr hF y,
      degree_completeBipartiteGraph_inl n m x,
      degree_completeBipartiteGraph_inr n m y] at h1 h2
    exact ⟨h1, h2⟩
  have ha_pos : ∀ x : Fin n, 1 ≤ rowCount P x := fun x ↦
    Nat.pos_of_ne_zero (bipartiteTwoColorSpec_row_ne_zero hn hm hspec x)
  have ha_lt : ∀ x : Fin n, rowCount P x ≤ m - 1 := fun x ↦ by
    have hne := bipartiteTwoColorSpec_row_ne_zero hn hm (bipartiteTwoColorSpec_compl hspec) x
    have hadd := rowCount_compl P x
    omega
  have hb_pos : ∀ y : Fin m, 1 ≤ colCount P y := fun y ↦
    Nat.pos_of_ne_zero
      (bipartiteTwoColorSpec_row_ne_zero hm hn (bipartiteTwoColorSpec_transpose hspec) y)
  have hb_lt : ∀ y : Fin m, colCount P y ≤ n - 1 := fun y ↦ by
    have hne := bipartiteTwoColorSpec_row_ne_zero hm hn
      (bipartiteTwoColorSpec_compl (bipartiteTwoColorSpec_transpose hspec)) y
    have hadd := colCount_compl P y
    have htr : rowCount (fun y' x' ↦ ¬ P x' y') y = colCount (fun x' y' ↦ ¬ P x' y') y := rfl
    omega
  let x₀ : Fin n := ⟨0, by omega⟩
  have ha_x₀ : rowCount P x₀ = m - 1 := by
    have hcomp_pos : 0 < rowCount (fun x y ↦ ¬ P x y) x₀ := by
      have hadd := rowCount_compl P x₀
      have := ha_lt x₀
      omega
    obtain ⟨y₂, hy₂_mem⟩ := Finset.card_pos.mp hcomp_pos
    have hnot : ¬ P x₀ y₂ := (Finset.mem_filter.mp hy₂_mem).2
    have hc := (hspec x₀ y₂).2 hnot
    have := ha_pos x₀
    have := ha_lt x₀
    have := hb_pos y₂
    have := hb_lt y₂
    omega
  have hb_all : ∀ y : Fin m, colCount P y = n - 1 := fun y ↦ by
    have hcomp_pos : 0 < colCount (fun x y' ↦ ¬ P x y') y := by
      have hadd := colCount_compl P y
      have := hb_lt y
      omega
    obtain ⟨x₂, hx₂_mem⟩ := Finset.card_pos.mp hcomp_pos
    have hnot : ¬ P x₂ y := (Finset.mem_filter.mp hx₂_mem).2
    have hc := (hspec x₂ y).2 hnot
    have := ha_pos x₂
    have := ha_lt x₂
    have := hb_pos y
    have := hb_lt y
    omega
  obtain ⟨y₁, hy₁_mem⟩ := (Finset.card_pos (s := Finset.univ.filter (P x₀))).mp (by
    change 0 < rowCount P x₀
    have := ha_pos x₀
    omega)
  have hx₀y₁ : P x₀ y₁ := (Finset.mem_filter.mp hy₁_mem).2
  have hc_in := (hspec x₀ y₁).1 hx₀y₁
  rw [ha_x₀, hb_all y₁] at hc_in
  omega

/-- Exact conflict-free chromatic index of complete bipartite graphs: for all $n \ge 3$ and
$m \ge 3$, $\chi'_{\mathrm{CF}}(K_{n,m}) = 3$, demonstrating tightness of `thm_bipartite` and
`conj_bipartite`. -/
theorem conflictFreeChromaticIndex_completeBipartiteGraph {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).conflictFreeChromaticIndex = 3 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let G := completeBipartiteGraph (Fin n) (Fin m)
  rw [show (3 : ℕ∞) = ((2 + 1 : ℕ) : ℕ∞) by rfl, G.conflictFreeChromaticIndex_eq_succ_iff]
  refine ⟨?_, not_isConflictFreeEdgeColorable_completeBipartiteGraph_two hn hm⟩
  exact (G.conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable 3).mp
    (conj_bipartite (IsBipartite.completeBipartiteGraph (Fin n) (Fin m))
      (hasNoIsolatedVertices_completeBipartiteGraph (Fin n) (Fin m)))

/-- Exact subgraph conflict-free chromatic index of complete bipartite graphs: for all $n \ge 3$
and $m \ge 3$, $\chi'_{\mathrm{sCF}}(K_{n,m}) = 2$, demonstrating tightness of `thm_bipartite`
and `thm_general_bound`. -/
theorem subgraphConflictFreeChromaticIndex_completeBipartiteGraph {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).subgraphConflictFreeChromaticIndex = 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, subgraphConflictFreeChromaticIndex_eq_succ_iff]
  refine ⟨isSubgraphConflictFreeEdgeColorable_two_of_isBipartite
      (IsBipartite.completeBipartiteGraph (Fin n) (Fin m))
      (hasNoIsolatedVertices_completeBipartiteGraph (Fin n) (Fin m)),
    fun h1 ↦ not_isConflictFreeEdgeColorable_completeBipartiteGraph_two hn hm
      h1.isConflictFreeEdgeColorable_succ⟩

/-- Joint intended-domain non-vacuity and tightness verification on $K_{3,3}$: $K_{3,3}$ is a
bipartite graph without isolated vertices achieving $\chi'_{\mathrm{sCF}}(K_{3,3}) = 2$ and
$\chi'_{\mathrm{CF}}(K_{3,3}) = 3$. -/
theorem completeBipartiteGraph_fin_three_tightness :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsBipartite ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).HasNoIsolatedVertices ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).subgraphConflictFreeChromaticIndex = 2 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).conflictFreeChromaticIndex = 3 :=
  ⟨IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3),
    hasNoIsolatedVertices_completeBipartiteGraph (Fin 3) (Fin 3),
    subgraphConflictFreeChromaticIndex_completeBipartiteGraph le_rfl le_rfl,
    conflictFreeChromaticIndex_completeBipartiteGraph le_rfl le_rfl⟩

end CompleteBipartiteTightness

end Papers.arxiv_2604_24183
