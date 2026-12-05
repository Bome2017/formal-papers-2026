module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Baligacs, Bartłomiej Bosek, Paweł
   Putra, Marek Sokołowski, Anna Zych-Pawlewicz, "A tight lower bound for malicious online
   bipartite matching with limited recourse budget", arXiv:2608.22524,
   https://arxiv.org/abs/2608.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22524.GirthSubdivision
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Matching Addition Preserving Logarithmic Girth (Section 3.2)

This module formalizes Lemma (`lem:add_matching`) of Section 3.2 (`sec:construct_G`) of Baligács,
Bosek, Putra, Sokołowski, and Zych-Pawlewicz (`arXiv:2608.22524`):

## Main results

- `lem_add_matching`: Given a graph `G` on `n ≥ 16` vertices with all degrees in `{2, 3}` and
  `girth(G) ≥ log₂(n) / 2`, one can add a matching `M` among degree-2 vertices (disjoint from
  `E(G)`) such that `G' = G ⊔ fromEdgeSet M` still satisfies `girth(G') ≥ log₂(n) / 2` and has at
  most `√n` vertices of degree `2`.
-/

public section

namespace Papers.arxiv_2608_22524

open Finset SimpleGraph

/-- Any walk traversing an edge `e` decomposes into prefix and suffix subwalks around a single
occurrence of `e`. -/
private theorem walk_split_at_edge {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {e : Sym2 V}, e ∈ p.edges →
      ∃ (x y : V) (p₁ : G.Walk a x) (p₂ : G.Walk y b),
        s(x, y) = e ∧
        p₁.length + 1 + p₂.length = p.length ∧
        p.edges = p₁.edges ++ e :: p₂.edges
  | _, _, .nil, _, he => by simp at he
  | a, _, .cons (v := v) h q, e, he => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · refine ⟨a, v, .nil, q, rfl, ?_, by simp⟩
      simp [Nat.add_comm]
    · obtain ⟨x, y, q₁, q₂, hxy, hlen, hedges⟩ := walk_split_at_edge q hq
      refine ⟨x, y, .cons h q₁, q₂, hxy, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons]
        omega
      · simp [SimpleGraph.Walk.edges_cons, hedges]

/-- Adding a single edge `{u, v}` between two non-adjacent vertices whose walks all have length
at least `g₀ - 1` preserves the lower bound `g₀` on all cycle lengths. -/
private theorem cycle_length_ge_sup_edge {V : Type*}
    {G : SimpleGraph V} {g₀ : ℝ}
    (hg : ∀ (w : V) (c : G.Walk w w), c.IsCycle → g₀ ≤ (c.length : ℝ))
    {u v : V}
    (hdist : ∀ (p : G.Walk u v), g₀ - 1 ≤ (p.length : ℝ))
    {w : V} (c : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk w w) (hc : c.IsCycle) :
    g₀ ≤ (c.length : ℝ) := by
  by_cases hmem : s(u, v) ∈ c.edges
  · let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    obtain ⟨x, y, p₁, p₂, hxy, hlen, hedges⟩ := walk_split_at_edge c hmem
    let r : G'.Walk y x := p₂.append p₁
    have hr_len : r.length + 1 = c.length := by
      simp only [r, SimpleGraph.Walk.length_append]
      omega
    have hr_no_uv : s(u, v) ∉ r.edges := by
      have hnod : c.edges.Nodup := hc.edges_nodup
      rw [hedges] at hnod
      have hdisj := List.nodup_append.mp hnod
      have hnot_p2 : s(u, v) ∉ p₂.edges := (List.nodup_cons.mp hdisj.2.1).1
      have hnot_p1 : s(u, v) ∉ p₁.edges := fun h1 ↦
        hdisj.2.2 s(u, v) h1 s(u, v) List.mem_cons_self rfl
      simp only [r, SimpleGraph.Walk.edges_append, List.mem_append]
      rintro (h | h)
      · exact hnot_p2 h
      · exact hnot_p1 h
    have hr_in_G : ∀ e ∈ r.edges, e ∈ G.edgeSet := by
      intro e he
      have heG' : e ∈ G'.edgeSet := r.edges_subset_edgeSet he
      have hne_uv : e ≠ s(u, v) := fun h ↦ hr_no_uv (h ▸ he)
      induction e using Sym2.ind with
      | _ a b =>
        rcases heG' with hG | hnew
        · exact hG
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
          exact (hne_uv hnew.1).elim
    let pG : G.Walk y x := r.transfer G hr_in_G
    have hpG_len : pG.length + 1 = c.length := by simpa [pG] using hr_len
    rw [Sym2.eq_iff] at hxy
    have hge : g₀ - 1 ≤ (pG.length : ℝ) := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hdist pG.reverse
      · exact hdist pG
    have hcast : (c.length : ℝ) = (pG.length : ℝ) + 1 := by exact_mod_cast hpG_len.symm
    linarith
  · have hc_in_G : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have heG' := c.edges_subset_edgeSet he
      have hne_uv : e ≠ s(u, v) := fun h ↦ hmem (h ▸ he)
      induction e using Sym2.ind with
      | _ a b =>
        rcases heG' with hG | hnew
        · exact hG
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
          exact (hne_uv hnew.1).elim
    have hcycG : (c.transfer G hc_in_G).IsCycle := hc.transfer hc_in_G
    have := hg w (c.transfer G hc_in_G) hcycG
    simpa using this

/-- In a subcubic graph, a ball of radius `r ≥ 1` around a degree-2 vertex has cardinality at
most `2 ^ (r + 1) - 1`. -/
private theorem card_ball_le_of_subcubic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsubcubic : ∀ w : V, G.degree w ≤ 3)
    {v : V} (hv : G.degree v = 2) (r : ℕ) (hr : 1 ≤ r) :
    (Finset.univ.filter fun w : V ↦ G.edist v w ≤ (r : ℕ∞)).card ≤ 2 ^ (r + 1) - 1 := by
  classical
  let L : ℕ → Finset V := fun k ↦ Finset.univ.filter fun w : V ↦ G.edist v w = (k : ℕ∞)
  have hL0 : (L 0).card = 1 := by
    have heq : L 0 = {v} := by
      ext w
      simp only [L, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
        SimpleGraph.edist_eq_zero_iff]
      exact eq_comm
    rw [heq, Finset.card_singleton]
  have hL1 : (L 1).card = 2 := by
    have heq : L 1 = G.neighborFinset v := by
      ext w
      simp only [L, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset,
        Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj]
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hv]
  have hL_step : ∀ k : ℕ, 1 ≤ k → (L (k + 1)).card ≤ 2 * (L k).card := by
    intro k hk
    have hsub_biUnion : L (k + 1) ⊆ (L k).biUnion (fun u ↦ G.neighborFinset u ∩ L (k + 1)) := by
      intro w hw
      have hed : G.edist v w = ((k + 1 : ℕ) : ℕ∞) := (mem_filter.mp hw).2
      obtain ⟨p, hplen⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hed
      have hp_not_nil : ¬ p.Nil := by cases p <;> simp at hplen ⊢
      let u := p.penultimate
      have huv : G.Adj u w := p.adj_penultimate hp_not_nil
      have hdrop_len : p.dropLast.length = k := by
        have := SimpleGraph.Walk.length_dropLast_add_one hp_not_nil; omega
      have hu_le : G.edist v u ≤ (k : ℕ∞) := by
        rw [← hdrop_len]; exact SimpleGraph.edist_le p.dropLast
      have hu_ge : (k : ℕ∞) ≤ G.edist v u := by
        have htri := SimpleGraph.edist_triangle (G := G) (u := v) (v := u) (w := w)
        have huw1 : G.edist u w = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr huv
        rw [hed, huw1] at htri
        cases hval : G.edist v u with
        | top => exact le_top
        | coe m =>
          rw [hval] at htri
          have hnat : k + 1 ≤ m + 1 := by exact_mod_cast htri
          exact Nat.cast_le.mpr (by omega)
      have hu_mem : u ∈ L k := mem_filter.mpr ⟨mem_univ u, le_antisymm hu_le hu_ge⟩
      have hw_nbr : w ∈ G.neighborFinset u := by rw [SimpleGraph.mem_neighborFinset]; exact huv
      exact mem_biUnion.mpr ⟨u, hu_mem, mem_inter.mpr ⟨hw_nbr, hw⟩⟩
    have hdeg_fwd : ∀ u ∈ L k, (G.neighborFinset u ∩ L (k + 1)).card ≤ 2 := by
      intro u hu
      have hed : G.edist v u = (k : ℕ∞) := (mem_filter.mp hu).2
      obtain ⟨p, hplen⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hed
      have hp_not_nil : ¬ p.Nil := by
        cases p
        · simp at hplen; omega
        · simp
      let prev := p.penultimate
      have hprev_adj : G.Adj prev u := p.adj_penultimate hp_not_nil
      have hdrop_len : p.dropLast.length = k - 1 := by
        have := SimpleGraph.Walk.length_dropLast_add_one hp_not_nil; omega
      have hprev_le : G.edist v prev ≤ ((k - 1 : ℕ) : ℕ∞) := by
        rw [← hdrop_len]; exact SimpleGraph.edist_le p.dropLast
      have hprev_not_next : prev ∉ L (k + 1) := by
        intro hmem
        have hed' : G.edist v prev = ((k + 1 : ℕ) : ℕ∞) := (mem_filter.mp hmem).2
        rw [hed'] at hprev_le
        have hnat : k + 1 ≤ k - 1 := by exact_mod_cast hprev_le
        omega
      have hsub_erase : G.neighborFinset u ∩ L (k + 1) ⊆ (G.neighborFinset u).erase prev := by
        intro w hw
        rcases mem_inter.mp hw with ⟨hwN, hwL⟩
        exact mem_erase.mpr ⟨fun heq ↦ hprev_not_next (heq ▸ hwL), hwN⟩
      have hprev_mem : prev ∈ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]; exact hprev_adj.symm
      have hcard := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem hprev_mem, SimpleGraph.card_neighborFinset_eq_degree] at hcard
      have := hsubcubic u
      omega
    calc
      (L (k + 1)).card
          ≤ ((L k).biUnion (fun u ↦ G.neighborFinset u ∩ L (k + 1))).card :=
            Finset.card_le_card hsub_biUnion
      _ ≤ ∑ u ∈ L k, (G.neighborFinset u ∩ L (k + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ L k, 2 := Finset.sum_le_sum hdeg_fwd
      _ = 2 * (L k).card := by simp [mul_comm]
  have hL_pow : ∀ k : ℕ, 1 ≤ k → (L k).card ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simpa using hL1.le
      · calc
          (L (m + 1)).card ≤ 2 * (L m).card := hL_step m (by omega)
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (ih (by omega))
          _ = 2 ^ (m + 1) := by ring
  have hball_sub : (Finset.univ.filter fun w : V ↦ G.edist v w ≤ (r : ℕ∞)) ⊆
      (Finset.range (r + 1)).biUnion L := by
    intro w hw
    have hle : G.edist v w ≤ (r : ℕ∞) := (mem_filter.mp hw).2
    cases hval : G.edist v w with
    | top => rw [hval] at hle; simp at hle
    | coe m =>
      rw [hval] at hle
      have hm : m ≤ r := Nat.cast_le.mp hle
      exact mem_biUnion.mpr ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm),
        mem_filter.mpr ⟨mem_univ w, hval⟩⟩
  have hsum_pow : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n + 1), (L k).card ≤ 2 ^ (n + 1) - 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp [Finset.sum_range_succ, hL0, hL1]
      · rw [Finset.sum_range_succ]
        have h1 := ih (by omega)
        have h2 := hL_pow (m + 1) (by omega)
        have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
        omega
  calc
    (Finset.univ.filter fun w : V ↦ G.edist v w ≤ (r : ℕ∞)).card
        ≤ ((Finset.range (r + 1)).biUnion L).card := Finset.card_le_card hball_sub
    _ ≤ ∑ k ∈ Finset.range (r + 1), (L k).card := Finset.card_biUnion_le
    _ ≤ 2 ^ (r + 1) - 1 := hsum_pow r hr

/-- **Lemma (`lem:add_matching`)**: Let `G` be a graph on `n ≥ 16` vertices such that every
vertex has degree `2` or `3`, and assume `girth(G) ≥ log₂(n) / 2`. Then one can add a matching
`M` between the degree-2 vertices of `G` (disjoint from `E(G)`) such that the resulting graph
`G' = G ⊔ fromEdgeSet M` still satisfies `girth(G') ≥ log₂(n) / 2` and has at most `√n`
vertices of degree `2`. -/
theorem lem_add_matching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 16 ≤ Fintype.card V)
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3)
    (hgirth : Real.logb 2 (Fintype.card V) / 2 ≤ (G.girth : ℝ)) :
    ∃ M : Finset (Sym2 V),
      IsEdgeMatching (M : Set (Sym2 V)) ∧
      (∀ e ∈ M, ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ v ∈ e, G.degree v = 2) ∧
      let G' := G ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 V))
      Real.logb 2 (Fintype.card V) / 2 ≤ (G'.girth : ℝ) ∧
      ((Finset.univ.filter fun v : V ↦
          have := Classical.decRel G'.Adj
          G'.degree v = 2).card : ℝ) ≤ Real.sqrt (Fintype.card V) := by
  classical
  set n := Fintype.card V
  set g₀ := Real.logb 2 (n : ℝ) / 2
  have hG_not_acyc : ¬ G.IsAcyclic := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hsum : 2 * n ≤ 2 * G.edgeFinset.card := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      calc
        2 * n = ∑ _v : V, 2 := by simp [n, mul_comm]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ by
          rcases hdeg v with h2 | h3 <;> omega
    have hle_ncard : Nat.card V ≤ G.edgeSet.ncard := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hle_ncard
    exact fun hacyc ↦ hacyc c hc
  let Valid : Finset (Sym2 V) → Prop := fun M ↦
    IsEdgeMatching (M : Set (Sym2 V)) ∧
    (∀ e ∈ M, ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ v ∈ e, G.degree v = 2) ∧
    (∀ (w : V) (c : (G ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).Walk w w),
      c.IsCycle → g₀ ≤ (c.length : ℝ))
  let validSet : Finset (Finset (Sym2 V)) := Finset.univ.filter Valid
  have hempty_valid : Valid ∅ := by
    refine ⟨IsEdgeMatching.mk (by intro _ h; simp at h), by intro _ h; simp at h, ?_⟩
    intro w c hc
    have hle : G.girth ≤ c.length := by
      have hcG : (c.transfer G (fun e he ↦ by
        have := c.edges_subset_edgeSet he
        simpa [SimpleGraph.fromEdgeSet_empty] using this)).IsCycle := hc.transfer _
      simpa using hcG.girth_le_length
    exact hgirth.trans (Nat.cast_le.mpr hle)
  have hne_valid : validSet.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, hempty_valid⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image validSet Finset.card hne_valid
  obtain ⟨hM_match, hM_edges, hM_cycles⟩ := (mem_filter.mp hM_mem).2
  let G' := G ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 V))
  have hG'_not_acyc : ¬ G'.IsAcyclic := by
    intro hacyc
    apply hG_not_acyc
    intro w c hc
    exact hacyc (c.mapLe le_sup_left) (hc.mapLe le_sup_left)
  have hG'_girth : g₀ ≤ (G'.girth : ℝ) := by
    obtain ⟨w, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hG'_not_acyc
    rw [hlen]
    exact hM_cycles w c hc
  have hdeg_G' : ∀ v : V,
      (G'.degree v = G.degree v + 1 ∧ ∃ e ∈ M, v ∈ e) ∨
      (G'.degree v = G.degree v ∧ ∀ e ∈ M, v ∉ e) := by
    intro v
    by_cases hinc : ∃ e ∈ M, v ∈ e
    · left
      refine ⟨?_, hinc⟩
      obtain ⟨e, heM, hve⟩ := hinc
      obtain ⟨u, hvu_eq⟩ : ∃ u, e = s(v, u) := Sym2.mem_iff_exists.mp hve
      have hne_vu : v ≠ u := by
        intro h; subst h
        exact (hM_edges e heM).1 (by rw [hvu_eq, Sym2.mk_isDiag_iff])
      have hnot_G : ¬ G.Adj v u := by
        intro hadj; exact (hM_edges e heM).2.1 (by rw [hvu_eq]; exact hadj)
      have hnbr_eq : G'.neighborFinset v = insert u (G.neighborFinset v) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, mem_insert, G', SimpleGraph.sup_adj,
          SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
        constructor
        · rintro (hG | ⟨hwM, hvw⟩)
          · right; exact hG
          · left
            have he_eq := hM_match.eq_of_mem hwM heM (Sym2.mem_mk_left v w) hve
            rw [hvu_eq, Sym2.eq_iff] at he_eq
            rcases he_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · rfl
            · exact (hvw rfl).elim
        · rintro (rfl | hG)
          · right; exact ⟨hvu_eq ▸ heM, hne_vu⟩
          · left; exact hG
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_eq,
        Finset.card_insert_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hnot_G),
        SimpleGraph.card_neighborFinset_eq_degree]
    · right
      push Not at hinc
      refine ⟨?_, hinc⟩
      have hnbr_eq : G'.neighborFinset v = G.neighborFinset v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.sup_adj,
          SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
        constructor
        · rintro (hG | ⟨hwM, _⟩)
          · exact hG
          · exact (hinc s(v, w) hwM (Sym2.mem_mk_left v w)).elim
        · exact Or.inl
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_eq,
        SimpleGraph.card_neighborFinset_eq_degree]
  have hG'_subcubic : ∀ v : V, G'.degree v ≤ 3 := by
    intro v
    rcases hdeg_G' v with ⟨h1, e, heM, hve⟩ | ⟨h1, _⟩
    · have := (hM_edges e heM).2.2 v hve; omega
    · rcases hdeg v with h2 | h3 <;> omega
  refine ⟨M, hM_match, hM_edges, hG'_girth, ?_⟩
  let X : Finset V := Finset.univ.filter fun v : V ↦ G'.degree v = 2
  have hX_eq : (Finset.univ.filter fun v : V ↦
      have := Classical.decRel G'.Adj
      G'.degree v = 2) = X := by
    ext v
    simp only [X, mem_filter, mem_univ, true_and]
    convert Iff.rfl
  rw [hX_eq]
  by_contra hgt
  push Not at hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hX_pos : 0 < X.card := by
    have : (0 : ℝ) < (X.card : ℝ) := hsqrt_pos.trans hgt
    exact_mod_cast this
  obtain ⟨v, hvX⟩ := Finset.card_pos.mp hX_pos
  have hv_deg2 : G'.degree v = 2 := (mem_filter.mp hvX).2
  have hg₀_ge2 : (2 : ℝ) ≤ g₀ := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hle : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hle
      norm_num at hle
      linarith
    dsimp only [g₀]; linarith
  let m : ℕ := Nat.floor g₀
  have hm_ge2 : 2 ≤ m := Nat.le_floor hg₀_ge2
  let r : ℕ := m - 1
  have hr_ge1 : 1 ≤ r := by omega
  let ball := Finset.univ.filter fun w : V ↦ G'.edist v w ≤ (r : ℕ∞)
  have hball_card : ball.card ≤ 2 ^ m - 1 := by
    have := card_ball_le_of_subcubic G' hG'_subcubic hv_deg2 r hr_ge1
    simpa [show r + 1 = m by omega] using this
  have h2m_le_sqrt : ((2 ^ m : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hm_le : (m : ℝ) ≤ g₀ := Nat.floor_le (by linarith)
    calc
      ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by norm_cast
      _ ≤ (2 : ℝ) ^ g₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
      _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; dsimp only [g₀]; ring
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      _ = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hball_lt_X : ball.card < X.card := by
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hball_real : (ball.card : ℝ) < (X.card : ℝ) := by
      have h1 : (ball.card : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) - 1 := by
        have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub hpow_pos, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hball_card
      linarith
    exact_mod_cast hball_real
  have hnot_sub : ¬ (X ⊆ ball) := fun hsub ↦
    not_le_of_gt hball_lt_X (Finset.card_le_card hsub)
  obtain ⟨u, huX, hu_not_ball⟩ := Finset.not_subset.mp hnot_sub
  have hu_deg2 : G'.degree u = 2 := (mem_filter.mp huX).2
  have hed_gt : (r : ℕ∞) < G'.edist v u := by
    have := mt (fun h ↦ mem_filter.mpr ⟨mem_univ u, h⟩) hu_not_ball
    exact lt_of_not_ge this
  have hed_ge_m : (m : ℕ∞) ≤ G'.edist v u := by
    cases hval : G'.edist v u with
    | top => exact le_top
    | coe d =>
      rw [hval] at hed_gt
      have hlt : r < d := Nat.cast_lt.mp hed_gt
      exact Nat.cast_le.mpr (by omega)
  have hvu_ne : v ≠ u := by
    intro h; subst h; simp at hed_ge_m; omega
  have hvu_not_G' : ¬ G'.Adj v u := by
    intro hadj
    have h1 : G'.edist v u = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    rw [h1] at hed_ge_m
    have : m ≤ 1 := Nat.cast_le.mp hed_ge_m
    omega
  have hnot_inc_M : ∀ x : V, G'.degree x = 2 → G.degree x = 2 ∧ ∀ e ∈ M, x ∉ e := by
    intro x hx2
    rcases hdeg_G' x with ⟨h1, e, heM, hxe⟩ | ⟨h1, hno⟩
    · have := (hM_edges e heM).2.2 x hxe; omega
    · exact ⟨h1 ▸ hx2, hno⟩
  obtain ⟨hvG2, hv_notM⟩ := hnot_inc_M v hv_deg2
  obtain ⟨huG2, hu_notM⟩ := hnot_inc_M u hu_deg2
  let M' := insert s(v, u) M
  have hvu_notM : s(v, u) ∉ M := fun h ↦ hv_notM s(v, u) h (Sym2.mem_mk_left v u)
  have hM'_valid : Valid M' := by
    refine ⟨?_, ?_, ?_⟩
    · refine IsEdgeMatching.mk fun e₁ h₁ e₂ h₂ x hx₁ hx₂ ↦ ?_
      rw [Finset.mem_coe, mem_insert] at h₁ h₂
      rcases h₁ with rfl | h1 <;> rcases h₂ with rfl | h2
      · rfl
      · rw [Sym2.mem_iff] at hx₁
        rcases hx₁ with rfl | rfl
        · exact (hv_notM e₂ h2 hx₂).elim
        · exact (hu_notM e₂ h2 hx₂).elim
      · rw [Sym2.mem_iff] at hx₂
        rcases hx₂ with rfl | rfl
        · exact (hv_notM e₁ h1 hx₁).elim
        · exact (hu_notM e₁ h1 hx₁).elim
      · exact hM_match.eq_of_mem h1 h2 hx₁ hx₂
    · intro e he
      rcases mem_insert.mp he with rfl | heM
      · refine ⟨by rw [Sym2.mk_isDiag_iff]; exact hvu_ne, ?_, ?_⟩
        · intro hadj; exact hvu_not_G' (Or.inl hadj)
        · intro x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact hvG2
          · exact huG2
      · exact hM_edges e heM
    · have hG''_eq : G ⊔ SimpleGraph.fromEdgeSet (M' : Set (Sym2 V)) =
          G' ⊔ SimpleGraph.fromEdgeSet {s(v, u)} := by
        ext x y
        simp only [M', G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      intro w c hc
      let c' : (G' ⊔ SimpleGraph.fromEdgeSet {s(v, u)}).Walk w w :=
        c.transfer (G' ⊔ SimpleGraph.fromEdgeSet {s(v, u)})
          (fun e he ↦ by rw [← hG''_eq]; exact c.edges_subset_edgeSet he)
      have hc' : c'.IsCycle := hc.transfer _
      have hlen_eq : c'.length = c.length := SimpleGraph.Walk.length_transfer c _
      rw [← hlen_eq]
      apply cycle_length_ge_sup_edge hM_cycles _ c' hc'
      intro p
      have hplen : (m : ℕ∞) ≤ (p.length : ℕ∞) := hed_ge_m.trans (SimpleGraph.edist_le p)
      have hplen_nat : m ≤ p.length := Nat.cast_le.mp hplen
      have hm_gt : g₀ - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one g₀
        linarith
      have hcast : (m : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hplen_nat
      linarith
  have hcard_le := hM_max M' (mem_filter.mpr ⟨mem_univ _, hM'_valid⟩)
  rw [Finset.card_insert_of_notMem hvu_notM] at hcard_le
  omega

end Papers.arxiv_2608_22524
