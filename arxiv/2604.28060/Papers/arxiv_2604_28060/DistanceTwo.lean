module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.DistanceExtremal
public import PaperLib.Combinatorics.ExtremalGraphTheory.KangPikhurko

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Triangle-Free Distance-Two Graphs

This module formalizes the exact distance-two triangle-free extremal theorem of
He–Salia–Tompkins–Zhu (`arXiv:2604.28060`) under standard Lean axioms: for every integer `n ≥ 5`,

$$\mathrm{ex}_2(n, K_3) = \left\lfloor \frac{(n - 1)^2}{4} \right\rfloor + 1,$$

and the extremal `n`-vertex graphs `G` are precisely the complements of the Kang–Pikhurko
extremal non-bipartite triangle-free graphs (`SimpleGraph.IsKangPikhurkoGraph`). Equivalently,
the extremal graphs are the complements of graphs obtained from a bipartite Turán graph
`T(n - 1, 2)` with bipartition `(A, B)` by fixing `a₁ ∈ A` and a nontrivial partition
`B = B' ⊔ B''`, removing all edges between `a₁` and `B'`, and introducing a new vertex `a₂`
adjacent precisely to `{a₁} ∪ B'`.

## Main results

- `Papers.arxiv_2604_28060.card_edgeFinset_distGraph_two_le_of_isBipartite`: if `G.distGraph 2`
  is bipartite, then `#(G.distGraph 2).edgeFinset ≤ (Fintype.card V - 1) ^ 2 / 4`.
- `Papers.arxiv_2604_28060.card_edgeFinset_distGraph_two_le`: if `G.distGraph 2` is
  triangle-free, then `#(G.distGraph 2).edgeFinset ≤ (Fintype.card V - 1) ^ 2 / 4 + 1`.
- `Papers.arxiv_2604_28060.distGraph_two_compl_eq_of_isKangPikhurkoGraph`: the complement of
  any Kang–Pikhurko graph `H` satisfies `(Hᶜ).distGraph 2 = H`.
- `Papers.arxiv_2604_28060.eq_compl_of_distGraph_two_eq_of_isKangPikhurkoGraph`: rigidity of
  the complement — if `G.distGraph 2 = H` and `H.IsKangPikhurkoGraph`, then `G = Hᶜ`.
- `Papers.arxiv_2604_28060.exists_isKangPikhurkoGraph_fin`: explicit construction of a
  Kang–Pikhurko graph on `Fin n` for every `n ≥ 5`.
- `Papers.arxiv_2604_28060.distExtremalNumber_two_top_fin_three`: exact value
  `SimpleGraph.distExtremalNumber 2 n (⊤ : SimpleGraph (Fin 3)) = (n - 1) ^ 2 / 4 + 1` for
  `5 ≤ n`.
- `Papers.arxiv_2604_28060.isDistExtremal_two_top_fin_three_iff` and
  `Papers.arxiv_2604_28060.isDistExtremal_two_top_fin_three_iff_from_turan`: complete
  characterization of distance-two triangle-free extremal graphs for `5 ≤ Fintype.card V`.
- `Papers.arxiv_2604_28060.isDistExtremal_two_compl_cycleGraph_five`: concrete witness on `5`
  vertices showing `(SimpleGraph.cycleGraph 5)ᶜ` is distance-two triangle-free extremal.
-/

public section

namespace Papers.arxiv_2604_28060

/-! ### Auxiliary lemmas -/

private lemma mul_le_sq_div_four {a b m : ℕ} (h : a + b ≤ m) :
    a * b ≤ m ^ 2 / 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by
    have hsq : (0 : ℤ) ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
    have h4 : 4 * ((a : ℤ) * b) ≤ ((a : ℤ) + b) ^ 2 := by nlinarith
    exact_mod_cast h4
  have h2 : (a + b) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
  omega

private lemma distGraph_two_adj_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    (G.distGraph 2).Adj u v ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ ∃ x : V, G.Adj u x ∧ G.Adj v x := by
  rw [SimpleGraph.distGraph_adj, Nat.cast_ofNat, SimpleGraph.edist_eq_two_iff]
  simp only [SimpleGraph.commonNeighbors, Set.Nonempty, Set.mem_inter_iff,
    SimpleGraph.mem_neighborSet]
  tauto

private lemma mem_kp_partition {V : Type*} [Fintype V]
    {a₁ a₂ : V} {A₀ B' B'' : Finset V}
    (hne : a₁ ≠ a₂) (ha₁A : a₁ ∉ A₀) (ha₁B' : a₁ ∉ B') (ha₁B'' : a₁ ∉ B'')
    (ha₂A : a₂ ∉ A₀) (ha₂B' : a₂ ∉ B') (ha₂B'' : a₂ ∉ B'')
    (hdAB' : Disjoint A₀ B') (hdAB'' : Disjoint A₀ B'') (hdB'B'' : Disjoint B' B'')
    (hcard : A₀.card + B'.card + B''.card + 2 = Fintype.card V) :
    ∀ v : V, v ∈ A₀ ∨ v ∈ B' ∨ v ∈ B'' ∨ v = a₁ ∨ v = a₂ := by
  classical
  let U : Finset V := A₀ ∪ B' ∪ B'' ∪ {a₁, a₂}
  have hd1 : Disjoint (A₀ ∪ B') B'' := Finset.disjoint_union_left.mpr ⟨hdAB'', hdB'B''⟩
  have hd2 : Disjoint (A₀ ∪ B' ∪ B'') {a₁, a₂} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'']
  have hU_card : U.card = Fintype.card V := by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hdAB', Finset.card_pair hne, hcard]
  have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hU_card
  intro v
  have hv : v ∈ U := hU_univ ▸ Finset.mem_univ v
  simpa only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hv

/-! ### Bipartite case and general upper bound -/

/-- If the distance-two graph `G.distGraph 2` of a finite simple graph `G` is bipartite, then it
has at most `(Fintype.card V - 1) ^ 2 / 4` edges. -/
theorem card_edgeFinset_distGraph_two_le_of_isBipartite
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel (G.distGraph 2).Adj]
    (h_bip : (G.distGraph 2).IsBipartite) :
    (G.distGraph 2).edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 := by
  classical
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · obtain ⟨v, _, hv_max⟩ :=
      Finset.exists_max_image Finset.univ (fun w ↦ (G.distGraph 2).degree w) hne
    set Δ : ℕ := (G.distGraph 2).degree v
    obtain ⟨c⟩ := h_bip
    let A : Finset V := Finset.univ.filter fun w ↦ c w ≠ c v
    let B : Finset V := Finset.univ.filter fun w ↦ c w = c v
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hwA hwB
      exact hwA hwB
    have hunion : A ∪ B = Finset.univ := by
      ext w
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq (c w) (c v)
    have hcard_add : A.card + B.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hbipW : (G.distGraph 2).IsBipartiteWith (A : Set V) (B : Set V) := by
      refine ⟨Finset.disjoint_coe.mpr hdisj, fun {x y} hxy ↦ ?_⟩
      have hne_c : c x ≠ c y := c.valid hxy
      simp only [A, B, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun ⟨k, hk⟩ ↦ by
        cases k with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr (Fin.ext (by simp; omega))
      rcases hfin2 (c v) with hv0 | hv1 <;>
        rcases hfin2 (c x) with hx0 | hx1 <;>
        rcases hfin2 (c y) with hy0 | hy1 <;>
        simp_all
    let N : Finset V := (G.distGraph 2).neighborFinset v
    have hNA : N ⊆ A := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (c.valid hu).symm
    have hN_card : N.card = Δ := (G.distGraph 2).card_neighborFinset_eq_degree (v := v)
    have hΔ_le : Δ ≤ A.card := hN_card ▸ Finset.card_le_card hNA
    by_cases hgt : Δ < A.card
    · have hsum : (G.distGraph 2).edgeFinset.card = ∑ w ∈ B, (G.distGraph 2).degree w :=
        (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbipW).symm
      have hle1 : (G.distGraph 2).edgeFinset.card ≤ B.card * Δ := by
        rw [hsum]
        calc
          ∑ w ∈ B, (G.distGraph 2).degree w ≤ ∑ _w ∈ B, Δ :=
            Finset.sum_le_sum fun w _ ↦ hv_max w (Finset.mem_univ w)
          _ = B.card * Δ := by simp
      exact hle1.trans (mul_le_sq_div_four (by omega))
    · have hA_eq : A.card = Δ := by omega
      have hNA_eq : N = A := Finset.eq_of_subset_of_card_le hNA (by omega)
      have hdeg_le : ∀ u ∈ A, (G.distGraph 2).degree u ≤ B.card - 1 := by
        intro u huA
        have huN : u ∈ N := hNA_eq ▸ huA
        rw [SimpleGraph.mem_neighborFinset, distGraph_two_adj_iff] at huN
        obtain ⟨_, _, x, hvx, hux⟩ := huN
        have hx_not_N : x ∉ N := by
          intro hxN
          rw [SimpleGraph.mem_neighborFinset, distGraph_two_adj_iff] at hxN
          exact hxN.2.1 hvx
        have hx_not_A : x ∉ A := hNA_eq ▸ hx_not_N
        have hxB : x ∈ B := by
          have : x ∈ A ∪ B := hunion ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp this with hA | hB
          · exact False.elim (hx_not_A hA)
          · exact hB
        have hnot_adj : ¬ (G.distGraph 2).Adj u x := by
          rw [distGraph_two_adj_iff]
          exact fun h ↦ h.2.1 hux
        have hsub : (G.distGraph 2).neighborFinset u ⊆ B.erase x := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          rw [Finset.mem_erase]
          refine ⟨fun hyx ↦ hnot_adj (hyx ▸ hy), ?_⟩
          rcases hbipW.2 hy with ⟨_, hyB⟩ | ⟨huB, _⟩
          · exact hyB
          · exact False.elim (Finset.disjoint_left.mp hdisj huA huB)
        calc
          (G.distGraph 2).degree u = ((G.distGraph 2).neighborFinset u).card :=
            ((G.distGraph 2).card_neighborFinset_eq_degree (v := u)).symm
          _ ≤ (B.erase x).card := Finset.card_le_card hsub
          _ = B.card - 1 := Finset.card_erase_of_mem hxB
      have hsum : (G.distGraph 2).edgeFinset.card = ∑ u ∈ A, (G.distGraph 2).degree u :=
        (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbipW).symm
      have hle1 : (G.distGraph 2).edgeFinset.card ≤ A.card * (B.card - 1) := by
        rw [hsum]
        calc
          ∑ u ∈ A, (G.distGraph 2).degree u ≤ ∑ _u ∈ A, (B.card - 1) :=
            Finset.sum_le_sum hdeg_le
          _ = A.card * (B.card - 1) := by simp
      have hvB : v ∈ B := by simp [B]
      have hB_pos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨v, hvB⟩
      exact hle1.trans (mul_le_sq_div_four (by omega))
  · have : IsEmpty V := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
      exact hne
    have h0 : (G.distGraph 2).edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with
      | _ a _ => exact isEmptyElim a
    omega

/-- Upper bound on the number of edges in a triangle-free distance-two graph: every finite simple
graph `G` whose distance-two graph is triangle-free has at most
`(Fintype.card V - 1) ^ 2 / 4 + 1` edges in `G.distGraph 2`. -/
theorem card_edgeFinset_distGraph_two_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel (G.distGraph 2).Adj]
    (h_tri : (G.distGraph 2).CliqueFree 3) :
    (G.distGraph 2).edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 + 1 := by
  by_cases h_bip : (G.distGraph 2).IsBipartite
  · exact (card_edgeFinset_distGraph_two_le_of_isBipartite G h_bip).trans (Nat.le_succ _)
  · exact SimpleGraph.card_edgeFinset_le_of_not_isBipartite_cliqueFree_three
      (G.distGraph 2) h_bip h_tri

/-! ### Complement of a Kang–Pikhurko graph and minimal-subgraph rigidity -/

/-- The complement of any Kang–Pikhurko graph `H` has distance-two graph equal to `H`. -/
theorem distGraph_two_compl_eq_of_isKangPikhurkoGraph
    {V : Type*} [Fintype V] {H : SimpleGraph V} (hH : H.IsKangPikhurkoGraph) :
    (Hᶜ).distGraph 2 = H := by
  obtain ⟨a₁, a₂, A₀, B', B'', hne, ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'',
    hdAB', hdAB'', hdB'B'', -, hA₀, hB', hB'', -, -, hadj⟩ := hH
  obtain ⟨a₀, ha₀⟩ := hA₀
  obtain ⟨b'₀, hb'₀⟩ := hB'
  obtain ⟨b''₀, hb''₀⟩ := hB''
  have hc_A₀_a₁ : ∀ x ∈ A₀, (Hᶜ).Adj x a₁ := by
    intro x hx
    rw [SimpleGraph.compl_adj, hadj]
    refine ⟨fun h ↦ ha₁A (h ▸ hx), ?_⟩
    have h1 : x ∉ B' := Finset.disjoint_left.mp hdAB' hx
    have h2 : x ∉ B'' := Finset.disjoint_left.mp hdAB'' hx
    have h3 : x ≠ a₁ := fun h ↦ ha₁A (h ▸ hx)
    have h4 : x ≠ a₂ := fun h ↦ ha₂A (h ▸ hx)
    simp [ha₁A, ha₁B', ha₁B'', hne, h1, h2, h3, h4]
  have hc_A₀_a₂ : ∀ x ∈ A₀, (Hᶜ).Adj x a₂ := by
    intro x hx
    rw [SimpleGraph.compl_adj, hadj]
    refine ⟨fun h ↦ ha₂A (h ▸ hx), ?_⟩
    have h1 : x ∉ B' := Finset.disjoint_left.mp hdAB' hx
    have h2 : x ∉ B'' := Finset.disjoint_left.mp hdAB'' hx
    have h3 : x ≠ a₁ := fun h ↦ ha₁A (h ▸ hx)
    have h4 : x ≠ a₂ := fun h ↦ ha₂A (h ▸ hx)
    simp [ha₂A, ha₂B', ha₂B'', hne.symm, h1, h2, h3, h4]
  have hc_B'_a₁ : ∀ x ∈ B', (Hᶜ).Adj x a₁ := by
    intro x hx
    rw [SimpleGraph.compl_adj, hadj]
    refine ⟨fun h ↦ ha₁B' (h ▸ hx), ?_⟩
    have h1 : x ∉ A₀ := Finset.disjoint_right.mp hdAB' hx
    have h2 : x ∉ B'' := Finset.disjoint_left.mp hdB'B'' hx
    have h3 : x ≠ a₁ := fun h ↦ ha₁B' (h ▸ hx)
    have h4 : x ≠ a₂ := fun h ↦ ha₂B' (h ▸ hx)
    simp [ha₁A, ha₁B', ha₁B'', hne, h1, h2, h3, h4]
  have hc_B''_a₂ : ∀ x ∈ B'', (Hᶜ).Adj x a₂ := by
    intro x hx
    rw [SimpleGraph.compl_adj, hadj]
    refine ⟨fun h ↦ ha₂B'' (h ▸ hx), ?_⟩
    have h1 : x ∉ A₀ := Finset.disjoint_right.mp hdAB'' hx
    have h2 : x ∉ B' := Finset.disjoint_right.mp hdB'B'' hx
    have h3 : x ≠ a₁ := fun h ↦ ha₁B'' (h ▸ hx)
    have h4 : x ≠ a₂ := fun h ↦ ha₂B'' (h ▸ hx)
    simp [ha₂A, ha₂B', ha₂B'', hne.symm, h1, h2, h3, h4]
  have hc_B'_B'' : ∀ x ∈ B', ∀ y ∈ B'', (Hᶜ).Adj x y := by
    intro x hx y hy
    rw [SimpleGraph.compl_adj, hadj]
    refine ⟨fun h ↦ Finset.disjoint_left.mp hdB'B'' hx (h ▸ hy), ?_⟩
    have h1 : x ∉ A₀ := Finset.disjoint_right.mp hdAB' hx
    have h2 : y ∉ A₀ := Finset.disjoint_right.mp hdAB'' hy
    have h3 : x ≠ a₁ := fun h ↦ ha₁B' (h ▸ hx)
    have h4 : x ≠ a₂ := fun h ↦ ha₂B' (h ▸ hx)
    have h5 : y ≠ a₁ := fun h ↦ ha₁B'' (h ▸ hy)
    have h6 : y ≠ a₂ := fun h ↦ ha₂B'' (h ▸ hy)
    simp [h1, h2, h3, h4, h5, h6]
  ext u w
  rw [distGraph_two_adj_iff]
  constructor
  · rintro ⟨huw, hnot_c, -⟩
    rw [SimpleGraph.compl_adj] at hnot_c
    by_contra hnotH
    exact hnot_c ⟨huw, hnotH⟩
  · intro hHu
    have huw : u ≠ w := H.ne_of_adj hHu
    have hnot_c : ¬ (Hᶜ).Adj u w := by
      rw [SimpleGraph.compl_adj]
      exact fun h ↦ h.2 hHu
    refine ⟨huw, hnot_c, ?_⟩
    rcases (hadj u w).mp hHu with
      ⟨huA, hwB' | hwB''⟩ | ⟨huB' | huB'', hwA⟩ |
      ⟨rfl, hwB''⟩ | ⟨huB'', rfl⟩ |
      ⟨rfl, rfl | hwB'⟩ | ⟨rfl | huB', rfl⟩
    · exact ⟨a₁, hc_A₀_a₁ u huA, hc_B'_a₁ w hwB'⟩
    · exact ⟨a₂, hc_A₀_a₂ u huA, hc_B''_a₂ w hwB''⟩
    · exact ⟨a₁, hc_B'_a₁ u huB', hc_A₀_a₁ w hwA⟩
    · exact ⟨a₂, hc_B''_a₂ u huB'', hc_A₀_a₂ w hwA⟩
    · exact ⟨b'₀, (hc_B'_a₁ b'₀ hb'₀).symm, (hc_B'_B'' b'₀ hb'₀ w hwB'').symm⟩
    · exact ⟨b'₀, (hc_B'_B'' b'₀ hb'₀ u huB'').symm, (hc_B'_a₁ b'₀ hb'₀).symm⟩
    · exact ⟨a₀, (hc_A₀_a₂ a₀ ha₀).symm, (hc_A₀_a₁ a₀ ha₀).symm⟩
    · exact ⟨b''₀, (hc_B''_a₂ b''₀ hb''₀).symm, hc_B'_B'' w hwB' b''₀ hb''₀⟩
    · exact ⟨a₀, (hc_A₀_a₁ a₀ ha₀).symm, (hc_A₀_a₂ a₀ ha₀).symm⟩
    · exact ⟨b''₀, hc_B'_B'' u huB' b''₀ hb''₀, (hc_B''_a₂ b''₀ hb''₀).symm⟩

/-- Minimal-subgraph rigidity for complements of Kang–Pikhurko graphs: if a simple graph `G`
satisfies `G.distGraph 2 = H` for a Kang–Pikhurko graph `H`, then `G = Hᶜ`. -/
theorem eq_compl_of_distGraph_two_eq_of_isKangPikhurkoGraph
    {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hdist : G.distGraph 2 = H) (hH : H.IsKangPikhurkoGraph) :
    G = Hᶜ := by
  obtain ⟨a₁, a₂, A₀, B', B'', hne, ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'',
    hdAB', hdAB'', hdB'B'', hcard, hA₀, hB', hB'', -, -, hadj⟩ := hH
  have hpart := mem_kp_partition hne ha₁A ha₁B' ha₁B'' ha₂A ha₂B' ha₂B''
    hdAB' hdAB'' hdB'B'' hcard
  obtain ⟨a₀, ha₀⟩ := hA₀
  obtain ⟨b'₀, hb'₀⟩ := hB'
  obtain ⟨b''₀, hb''₀⟩ := hB''
  have hle : ∀ {u w : V}, G.Adj u w → (Hᶜ).Adj u w := by
    intro u w huv
    rw [SimpleGraph.compl_adj]
    refine ⟨G.ne_of_adj huv, fun hHuw ↦ ?_⟩
    rw [← hdist, distGraph_two_adj_iff] at hHuw
    exact hHuw.2.1 huv
  have hnotH_of_G : ∀ {u w : V}, G.Adj u w → ¬ H.Adj u w := fun h ↦ by
    have hc := hle h
    rw [SimpleGraph.compl_adj] at hc
    exact hc.2
  have hcn_of_H : ∀ {u w : V}, H.Adj u w → ∃ z : V, G.Adj u z ∧ G.Adj w z := by
    intro u w hHuw
    rw [← hdist, distGraph_two_adj_iff] at hHuw
    exact hHuw.2.2
  have hadj_of_cn : ∀ {u w z : V}, u ≠ w → ¬ H.Adj u w → G.Adj u z → G.Adj w z → G.Adj u w := by
    intro u w z huw hnotH huz hwz
    by_contra hnotG
    have h2 : (G.distGraph 2).Adj u w := distGraph_two_adj_iff.mpr ⟨huw, hnotG, z, huz, hwz⟩
    rw [hdist] at h2
    exact hnotH h2
  -- Step 1: Every `a ∈ A₀` and every `b' ∈ B'` are `G`-adjacent to `a₁`.
  have hAB'_a₁ : ∀ a ∈ A₀, ∀ b' ∈ B', G.Adj a a₁ ∧ G.Adj b' a₁ := by
    intro a ha b' hb'
    have hHab' : H.Adj a b' := (hadj a b').mpr (Or.inl ⟨ha, Or.inl hb'⟩)
    obtain ⟨z, haz, hb'z⟩ := hcn_of_H hHab'
    have hz : z = a₁ := by
      rcases hpart z with hzA | hzB' | hzB'' | hz1 | hz2
      · exact False.elim (hnotH_of_G hb'z ((hadj b' z).mpr (Or.inr (Or.inl ⟨Or.inl hb', hzA⟩))))
      · exact False.elim (hnotH_of_G haz ((hadj a z).mpr (Or.inl ⟨ha, Or.inl hzB'⟩)))
      · exact False.elim (hnotH_of_G haz ((hadj a z).mpr (Or.inl ⟨ha, Or.inr hzB''⟩)))
      · exact hz1
      · exact False.elim (hnotH_of_G hb'z
          ((hadj b' z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr hb', hz2⟩)))))))
    exact hz ▸ ⟨haz, hb'z⟩
  have hA₀_a₁ : ∀ a ∈ A₀, G.Adj a a₁ := fun a ha ↦ (hAB'_a₁ a ha b'₀ hb'₀).1
  have hB'_a₁ : ∀ b' ∈ B', G.Adj b' a₁ := fun b' hb' ↦ (hAB'_a₁ a₀ ha₀ b' hb').2
  -- Step 2: Every `a ∈ A₀` and every `b'' ∈ B''` are `G`-adjacent to `a₂`.
  have hAB''_a₂ : ∀ a ∈ A₀, ∀ b'' ∈ B'', G.Adj a a₂ ∧ G.Adj b'' a₂ := by
    intro a ha b'' hb''
    have hHab'' : H.Adj a b'' := (hadj a b'').mpr (Or.inl ⟨ha, Or.inr hb''⟩)
    obtain ⟨z, haz, hb''z⟩ := hcn_of_H hHab''
    have hz : z = a₂ := by
      rcases hpart z with hzA | hzB' | hzB'' | hz1 | hz2
      · exact False.elim (hnotH_of_G hb''z
          ((hadj b'' z).mpr (Or.inr (Or.inl ⟨Or.inr hb'', hzA⟩))))
      · exact False.elim (hnotH_of_G haz ((hadj a z).mpr (Or.inl ⟨ha, Or.inl hzB'⟩)))
      · exact False.elim (hnotH_of_G haz ((hadj a z).mpr (Or.inl ⟨ha, Or.inr hzB''⟩)))
      · exact False.elim (hnotH_of_G hb''z
          ((hadj b'' z).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb'', hz1⟩))))))
      · exact hz2
    exact hz ▸ ⟨haz, hb''z⟩
  have hA₀_a₂ : ∀ a ∈ A₀, G.Adj a a₂ := fun a ha ↦ (hAB''_a₂ a ha b''₀ hb''₀).1
  have hB''_a₂ : ∀ b'' ∈ B'', G.Adj b'' a₂ := fun b'' hb'' ↦ (hAB''_a₂ a₀ ha₀ b'' hb'').2
  -- Step 3: `A₀`, `B'`, and `B''` are cliques in `G`.
  have hA₀_clique : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    refine hadj_of_cn hxy ?_ (hA₀_a₁ x hx) (hA₀_a₁ y hy)
    rw [hadj]
    have hx1 : x ≠ a₁ := fun h ↦ ha₁A (h ▸ hx)
    have hx2 : x ≠ a₂ := fun h ↦ ha₂A (h ▸ hx)
    have hy1 : y ≠ a₁ := fun h ↦ ha₁A (h ▸ hy)
    have hy2 : y ≠ a₂ := fun h ↦ ha₂A (h ▸ hy)
    simp [Finset.disjoint_left.mp hdAB' hx, Finset.disjoint_left.mp hdAB'' hx,
      Finset.disjoint_left.mp hdAB' hy, Finset.disjoint_left.mp hdAB'' hy, hx1, hx2, hy1, hy2]
  have hB'_clique : ∀ x ∈ B', ∀ y ∈ B', x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    refine hadj_of_cn hxy ?_ (hB'_a₁ x hx) (hB'_a₁ y hy)
    rw [hadj]
    have hx1 : x ≠ a₁ := fun h ↦ ha₁B' (h ▸ hx)
    have hx2 : x ≠ a₂ := fun h ↦ ha₂B' (h ▸ hx)
    have hy1 : y ≠ a₁ := fun h ↦ ha₁B' (h ▸ hy)
    have hy2 : y ≠ a₂ := fun h ↦ ha₂B' (h ▸ hy)
    simp [Finset.disjoint_right.mp hdAB' hx, Finset.disjoint_left.mp hdB'B'' hx,
      Finset.disjoint_right.mp hdAB' hy, Finset.disjoint_left.mp hdB'B'' hy, hx1, hx2, hy1, hy2]
  have hB''_clique : ∀ x ∈ B'', ∀ y ∈ B'', x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    refine hadj_of_cn hxy ?_ (hB''_a₂ x hx) (hB''_a₂ y hy)
    rw [hadj]
    have hx1 : x ≠ a₁ := fun h ↦ ha₁B'' (h ▸ hx)
    have hx2 : x ≠ a₂ := fun h ↦ ha₂B'' (h ▸ hx)
    have hy1 : y ≠ a₁ := fun h ↦ ha₁B'' (h ▸ hy)
    have hy2 : y ≠ a₂ := fun h ↦ ha₂B'' (h ▸ hy)
    simp [Finset.disjoint_right.mp hdAB'' hx, Finset.disjoint_right.mp hdB'B'' hx,
      Finset.disjoint_right.mp hdAB'' hy, Finset.disjoint_right.mp hdB'B'' hy, hx1, hx2, hy1, hy2]
  -- Step 4: Every `b' ∈ B'` and `b'' ∈ B''` are `G`-adjacent.
  have hB'_B'' : ∀ b' ∈ B', ∀ b'' ∈ B'', G.Adj b' b'' := by
    intro b' hb' b'' hb''
    have hHa₁b'' : H.Adj a₁ b'' :=
      (hadj a₁ b'').mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hb''⟩)))
    obtain ⟨z, ha₁z, hb''z⟩ := hcn_of_H hHa₁b''
    have hzB' : z ∈ B' := by
      rcases hpart z with hzA | hzB' | hzB'' | hz1 | hz2
      · exact False.elim (hnotH_of_G hb''z
          ((hadj b'' z).mpr (Or.inr (Or.inl ⟨Or.inr hb'', hzA⟩))))
      · exact hzB'
      · exact False.elim (hnotH_of_G ha₁z
          ((hadj a₁ z).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hzB''⟩)))))
      · exact False.elim (G.ne_of_adj ha₁z hz1.symm)
      · exact False.elim (hnotH_of_G ha₁z
          ((hadj a₁ z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hz2⟩)))))))
    by_cases hbz : b' = z
    · exact hbz ▸ hb''z.symm
    · refine hadj_of_cn (fun h ↦ Finset.disjoint_left.mp hdB'B'' hb' (h ▸ hb'')) ?_
        (hB'_clique b' hb' z hzB' hbz) hb''z
      rw [hadj]
      have hb'1 : b' ≠ a₁ := fun h ↦ ha₁B' (h ▸ hb')
      have hb'2 : b' ≠ a₂ := fun h ↦ ha₂B' (h ▸ hb')
      have hb''1 : b'' ≠ a₁ := fun h ↦ ha₁B'' (h ▸ hb'')
      have hb''2 : b'' ≠ a₂ := fun h ↦ ha₂B'' (h ▸ hb'')
      simp [Finset.disjoint_right.mp hdAB' hb', Finset.disjoint_right.mp hdAB'' hb'',
        hb'1, hb'2, hb''1, hb''2]
  -- Step 5: Combine `G ≤ Hᶜ` and `Hᶜ ≤ G`.
  ext u w
  refine ⟨fun huv ↦ hle huv, fun hcuw ↦ ?_⟩
  rw [SimpleGraph.compl_adj] at hcuw
  obtain ⟨huw, hnotH⟩ := hcuw
  rcases hpart u with huA | huB' | huB'' | hu1 | hu2 <;>
    rcases hpart w with hwA | hwB' | hwB'' | hw1 | hw2
  · exact hA₀_clique u huA w hwA huw
  · exact False.elim (hnotH ((hadj u w).mpr (Or.inl ⟨huA, Or.inl hwB'⟩)))
  · exact False.elim (hnotH ((hadj u w).mpr (Or.inl ⟨huA, Or.inr hwB''⟩)))
  · exact hw1 ▸ hA₀_a₁ u huA
  · exact hw2 ▸ hA₀_a₂ u huA
  · exact False.elim (hnotH ((hadj u w).mpr (Or.inr (Or.inl ⟨Or.inl huB', hwA⟩))))
  · exact hB'_clique u huB' w hwB' huw
  · exact hB'_B'' u huB' w hwB''
  · exact hw1 ▸ hB'_a₁ u huB'
  · exact False.elim (hnotH
      ((hadj u w).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr huB', hw2⟩)))))))
  · exact False.elim (hnotH ((hadj u w).mpr (Or.inr (Or.inl ⟨Or.inr huB'', hwA⟩))))
  · exact (hB'_B'' w hwB' u huB'').symm
  · exact hB''_clique u huB'' w hwB'' huw
  · exact False.elim (hnotH ((hadj u w).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨huB'', hw1⟩))))))
  · exact hw2 ▸ hB''_a₂ u huB''
  · exact hu1 ▸ (hA₀_a₁ w hwA).symm
  · exact hu1 ▸ (hB'_a₁ w hwB').symm
  · exact False.elim (hnotH ((hadj u w).mpr (Or.inr (Or.inr (Or.inl ⟨hu1, hwB''⟩)))))
  · exact False.elim (huw (hu1.trans hw1.symm))
  · exact False.elim (hnotH
      ((hadj u w).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl hu1, hw2⟩)))))))
  · exact hu2 ▸ (hA₀_a₂ w hwA).symm
  · exact False.elim (hnotH
      ((hadj u w).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, Or.inr hwB'⟩)))))))
  · exact hu2 ▸ (hB''_a₂ w hwB'').symm
  · exact False.elim (hnotH
      ((hadj u w).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu2, Or.inl hw1⟩)))))))
  · exact False.elim (huw (hu2.trans hw2.symm))

/-! ### Existence witness on `Fin n` and main extremal theorem -/

/-- For every `n ≥ 5`, there exists a Kang–Pikhurko graph on `Fin n`. -/
theorem exists_isKangPikhurkoGraph_fin {n : ℕ} (hn : 5 ≤ n) :
    ∃ H : SimpleGraph (Fin n), H.IsKangPikhurkoGraph := by
  let m : ℕ := (n - 3) / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : 2 + m + 1 < n := by omega
  let a₁ : Fin n := ⟨0, by omega⟩
  let a₂ : Fin n := ⟨1, by omega⟩
  let A₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ i.1 ∧ i.1 < 2 + m
  let B' : Finset (Fin n) := {⟨2 + m, by omega⟩}
  let B'' : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 + m + 1 ≤ i.1
  have hne : a₁ ≠ a₂ := by intro h; simp [a₁, a₂, Fin.ext_iff] at h
  have ha₁A : a₁ ∉ A₀ := by simp [a₁, A₀]
  have ha₁B' : a₁ ∉ B' := by simp [a₁, B', Fin.ext_iff]; omega
  have ha₁B'' : a₁ ∉ B'' := by simp [a₁, B'']
  have ha₂A : a₂ ∉ A₀ := by simp [a₂, A₀]
  have ha₂B' : a₂ ∉ B' := by simp [a₂, B', Fin.ext_iff]; omega
  have ha₂B'' : a₂ ∉ B'' := by simp [a₂, B'']
  have hdAB' : Disjoint A₀ B' := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [B', Finset.mem_singleton] at hx
    subst hx
    simp [A₀]
  have hdAB'' : Disjoint A₀ B'' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A₀, B'', Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  have hdB'B'' : Disjoint B' B'' := by
    rw [Finset.disjoint_left]
    intro x hxB' hxB''
    simp only [B', Finset.mem_singleton] at hxB'
    subst hxB'
    simp only [B'', Finset.mem_filter, Finset.mem_univ, true_and] at hxB''
    omega
  have hA₀_card : A₀.card = m := by
    have hEq : A₀ =
        (Finset.univ : Finset (Fin m)).image fun j ↦ (⟨2 + j.1, by omega⟩ : Fin n) := by
      ext i
      simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨i.1 - 2, by omega⟩, by ext; simp; omega⟩
      · rintro ⟨j, rfl⟩
        exact ⟨by simp, by simp⟩
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by omega)
  have hB'_card : B'.card = 1 := Finset.card_singleton _
  have hB''_card : B''.card = n - 3 - m := by
    have hEq : B'' =
        (Finset.univ : Finset (Fin (n - 3 - m))).image
          fun j ↦ (⟨2 + m + 1 + j.1, by omega⟩ : Fin n) := by
      ext i
      simp only [B'', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        exact ⟨⟨i.1 - (2 + m + 1), by omega⟩, by ext; simp; omega⟩
      · rintro ⟨j, rfl⟩
        simp
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by omega)
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u w ↦
        (u ∈ A₀ ∧ (w ∈ B' ∨ w ∈ B'')) ∨
        ((u ∈ B' ∨ u ∈ B'') ∧ w ∈ A₀) ∨
        (u = a₁ ∧ w ∈ B'') ∨
        (u ∈ B'' ∧ w = a₁) ∨
        (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
        ((u = a₁ ∨ u ∈ B') ∧ w = a₂)
      symm := ⟨fun u w h ↦ by
        rcases h with h | h | h | h | h | h
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
        · exact Or.inl ⟨h.2, h.1⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))))⟩
      loopless := ⟨fun u h ↦ by
        rcases h with
          ⟨huA, huB' | huB''⟩ | ⟨huB' | huB'', huA⟩ |
          ⟨rfl, huB''⟩ | ⟨huB'', rfl⟩ |
          ⟨rfl, h1 | huB'⟩ | ⟨h1 | huB', rfl⟩
        · exact Finset.disjoint_left.mp hdAB' huA huB'
        · exact Finset.disjoint_left.mp hdAB'' huA huB''
        · exact Finset.disjoint_left.mp hdAB' huA huB'
        · exact Finset.disjoint_left.mp hdAB'' huA huB''
        · exact ha₁B'' huB''
        · exact ha₁B'' huB''
        · exact hne h1.symm
        · exact ha₂B' huB'
        · exact hne h1.symm
        · exact ha₂B' huB'⟩ }
  refine ⟨H, a₁, a₂, A₀, B', B'', hne, ha₁A, ha₁B', ha₁B'', ha₂A, ha₂B', ha₂B'',
    hdAB', hdAB'', hdB'B'', ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ Iff.rfl⟩
  · rw [hA₀_card, hB'_card, hB''_card, Fintype.card_fin]; omega
  · exact Finset.card_pos.mp (by omega)
  · exact Finset.singleton_nonempty _
  · exact Finset.card_pos.mp (by omega)
  · rw [hA₀_card, hB'_card, hB''_card]; omega
  · rw [hA₀_card, hB'_card, hB''_card]; omega

/-- For every `n ≥ 5`, the distance-two triangle-free extremal number equals
`(n - 1) ^ 2 / 4 + 1`. -/
theorem distExtremalNumber_two_top_fin_three {n : ℕ} (hn : 5 ≤ n) :
    SimpleGraph.distExtremalNumber 2 n (⊤ : SimpleGraph (Fin 3)) = (n - 1) ^ 2 / 4 + 1 := by
  classical
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [← hcard, SimpleGraph.distExtremalNumber_top_fin_eq_iff (by omega : 2 ≤ 3)]
  refine ⟨fun G _ htri ↦ ?_, ?_⟩
  · rw [hcard]
    simpa only [hcard] using card_edgeFinset_distGraph_two_le G htri
  · obtain ⟨H, hH⟩ := exists_isKangPikhurkoGraph_fin hn
    refine ⟨Hᶜ, inferInstance, ?_, ?_⟩
    · rw [distGraph_two_compl_eq_of_isKangPikhurkoGraph hH]
      exact hH.cliqueFree_three
    · rw [distGraph_two_compl_eq_of_isKangPikhurkoGraph hH]
      exact hH.card_edgeFinset_eq.ge

/-- Characterization of distance-two triangle-free extremal graphs on `n ≥ 5` vertices: a simple
graph `G` is distance-two `K₃`-extremal if and only if its complement `Gᶜ` is a Kang–Pikhurko
graph. -/
theorem isDistExtremal_two_top_fin_three_iff {V : Type*} [Fintype V]
    (hcard : 5 ≤ Fintype.card V) (G : SimpleGraph V) :
    G.IsDistExtremal 2 (⊤ : SimpleGraph (Fin 3)) ↔ (Gᶜ).IsKangPikhurkoGraph := by
  classical
  rw [SimpleGraph.isDistExtremal_iff, distExtremalNumber_two_top_fin_three hcard,
    ← SimpleGraph.cliqueFree_iff_free_top_fin]
  constructor
  · rintro ⟨htri, hedges⟩
    have hnonbip : ¬ (G.distGraph 2).IsBipartite := by
      intro hbip
      have hle := card_edgeFinset_distGraph_two_le_of_isBipartite G hbip
      omega
    have hkp : (G.distGraph 2).IsKangPikhurkoGraph :=
      (SimpleGraph.card_edgeFinset_eq_iff_isKangPikhurkoGraph
        (G.distGraph 2) hnonbip htri).mp hedges
    have hG : G = (G.distGraph 2)ᶜ :=
      eq_compl_of_distGraph_two_eq_of_isKangPikhurkoGraph rfl hkp
    have hGc : Gᶜ = G.distGraph 2 := by
      conv_lhs => rw [hG]
      exact compl_compl _
    rwa [hGc]
  · intro hkp
    have hdist : G.distGraph 2 = Gᶜ := by
      simpa only [compl_compl] using distGraph_two_compl_eq_of_isKangPikhurkoGraph hkp
    rw [hdist]
    exact ⟨hkp.cliqueFree_three, by convert hkp.card_edgeFinset_eq⟩

/-- Turán-complement form of the characterization of distance-two triangle-free extremal graphs:
for `5 ≤ Fintype.card V`, `G` is distance-two `K₃`-extremal if and only if `Gᶜ` is obtained from
a bipartite Turán graph `turanGraph (Fintype.card V - 1) 2` on `V \ {a₂}` with bipartition
`(A, B)` by choosing `a₁ ∈ A` and a nontrivial partition `B = B' ⊔ B''`, removing all edges
between `a₁` and `B'`, and giving `a₂` neighborhood `{a₁} ∪ B'`. -/
theorem isDistExtremal_two_top_fin_three_iff_from_turan {V : Type*} [Fintype V]
    (hcard : 5 ≤ Fintype.card V) (G : SimpleGraph V) :
    G.IsDistExtremal 2 (⊤ : SimpleGraph (Fin 3)) ↔
      ∃ (a₁ a₂ : V) (A B B' B'' : Finset V),
        Disjoint A B ∧ a₂ ∉ A ∧ a₂ ∉ B ∧
        (∀ v : V, v ∈ A ∨ v ∈ B ∨ v = a₂) ∧
        a₁ ∈ A ∧ Disjoint B' B'' ∧
        (∀ v : V, v ∈ B ↔ v ∈ B' ∨ v ∈ B'') ∧
        B'.Nonempty ∧ B''.Nonempty ∧
        (∃ H : SimpleGraph {v : V // v ≠ a₂},
          Nonempty (H ≃g SimpleGraph.turanGraph (Fintype.card V - 1) 2) ∧
          (∀ x y : {v : V // v ≠ a₂},
            H.Adj x y ↔ (x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A))) ∧
        ∀ u w : V, (Gᶜ).Adj u w ↔
          (((u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A)) ∧
            ¬(u = a₁ ∧ w ∈ B') ∧ ¬(u ∈ B' ∧ w = a₁)) ∨
          (u = a₂ ∧ (w = a₁ ∨ w ∈ B')) ∨
          ((u = a₁ ∨ u ∈ B') ∧ w = a₂) := by
  rw [isDistExtremal_two_top_fin_three_iff hcard, SimpleGraph.isKangPikhurkoGraph_iff_from_turan]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcard, h⟩⟩

/-- Concrete extremal witness on `5` vertices: the complement of the `5`-cycle is distance-two
`K₃`-extremal. -/
theorem isDistExtremal_two_compl_cycleGraph_five :
    (SimpleGraph.cycleGraph 5)ᶜ.IsDistExtremal 2 (⊤ : SimpleGraph (Fin 3)) := by
  rw [isDistExtremal_two_top_fin_three_iff (by simp), compl_compl]
  exact SimpleGraph.isKangPikhurkoGraph_cycleGraph_five

end Papers.arxiv_2604_28060
