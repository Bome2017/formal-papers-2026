module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilian Marey, Paul Hilaire, Charlotte
   Laclau, "On the Realizability of Edge-Girth Sequences", arXiv:2607.25629v3,
   https://arxiv.org/abs/2607.25629v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25629.EdgeRemoval
public import Papers.arxiv_2607_25629.PathAttachment

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Base Cases of the Characterization

This module formalizes Section 4 (`sec:c5:base`) of *On the Realizability of Edge-Girth Sequences*
(`arXiv:2607.25629v3`), establishing the two base-case families for the inductive characterization:
the finite--infinite decomposition (Proposition 4.2, `prop:c5:decomposition`) via path graphs and
edge removal, and the exact characterization of realizable constant finite sequences
(Proposition 4.3, `prop:c5:constant`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_25629.edgeGirth_pathGraph`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_pathGraph`,
  `Papers.arxiv_2607_25629.realizable_replicate_top`: every edge of `pathGraph (m + 1)` has
  edge-girth `⊤`, realizing `Multiset.replicate m ⊤`.
* `Papers.arxiv_2607_25629.decomp_top_eq`,
  `Papers.arxiv_2607_25629.isFiniteAdmissibleSeq_filter_lt_top`,
  `Papers.arxiv_2607_25629.decomp_top_unique`,
  `Papers.arxiv_2607_25629.decomp_unique_top`,
  `Papers.arxiv_2607_25629.realizable_iff_finiteRealizable_filter`: unique finite--infinite
  decomposition and realizability equivalence (Proposition 4.2, `prop:c5:decomposition`).
* `Papers.arxiv_2607_25629.edgeGirth_cycleGraph`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_cycleGraph`,
  `Papers.arxiv_2607_25629.finiteRealizable_replicate_self`,
  `Papers.arxiv_2607_25629.finiteRealizable_replicate_mul`,
  `Papers.arxiv_2607_25629.finiteRealizable_replicate_iff`: edge-girth and edge-girth sequence
  of `cycleGraph g` and exact characterization of finitely realizable constant sequences
  (Proposition 4.3, `prop:c5:constant`).

## Source correspondence

Corresponds to `main.tex` Section 4 (`sec:c5:base`): Remark 4.1, Proposition 4.2
(`prop:c5:decomposition`), and Proposition 4.3 (`prop:c5:constant`).
-/

public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### 1. Edges not belonging to any cycle (Proposition 4.2, `prop:c5:decomposition`) -/

section Decomposition

/-- Every pair in `pathGraph (m + 1)` has edge-girth `⊤`, since `pathGraph (m + 1)` is acyclic
(Section 4, `sec:c5:base`). -/
theorem edgeGirth_pathGraph (m : ℕ) (e : Sym2 (Fin (m + 1))) :
    edgeGirth (pathGraph (m + 1)) e = ⊤ := by
  rw [edgeGirth_eq_top_iff]
  intro u w hw _
  exact (isAcyclic_pathGraph (m + 1)) w hw

private lemma card_edgeFinset_pathGraph (m : ℕ) [Fintype (pathGraph (m + 1)).edgeSet] :
    (pathGraph (m + 1)).edgeFinset.card = m := by
  have h := (isTree_pathGraph_add_one m).card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

/-- The edge-girth sequence of `pathGraph (m + 1)` consists of `m` copies of `⊤` (Section 4,
`sec:c5:base`). -/
theorem edgeGirthSeq_pathGraph (m : ℕ) :
    edgeGirthSeq (pathGraph (m + 1)) = Multiset.replicate m ⊤ := by
  classical
  have : Fintype (pathGraph (m + 1)).edgeSet := Fintype.ofFinite _
  rw [edgeGirthSeq_eq_map (pathGraph (m + 1))]
  have hconst :
      (pathGraph (m + 1)).edgeFinset.val.map (edgeGirth (pathGraph (m + 1))) =
        (pathGraph (m + 1)).edgeFinset.val.map (fun _ => (⊤ : ℕ∞)) :=
    Multiset.map_congr rfl fun e _ => edgeGirth_pathGraph m e
  rw [hconst, Multiset.map_const', Finset.card_val, card_edgeFinset_pathGraph m]

/-- For every `m : ℕ`, the constant `⊤` sequence of length `m` is realizable (Section 4,
`sec:c5:base`). -/
theorem realizable_replicate_top (m : ℕ) : Realizable (Multiset.replicate m ⊤) := by
  rw [← edgeGirthSeq_pathGraph m]
  exact realizable_of_connected (connected_pathGraph_add_one m)

/-- Every sequence `S : Multiset ℕ∞` splits into its `< ⊤` part and its `⊤` copies
(Proposition 4.2, `prop:c5:decomposition`). -/
theorem decomp_top_eq (S : Multiset ℕ∞) :
    S = S.filter (· < ⊤) + Multiset.replicate (S.count ⊤) ⊤ := by
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hx : x = ⊤
  · subst hx
    simp
  · have hlt : x < ⊤ := lt_top_iff_ne_top.mpr hx
    simp [hlt, Ne.symm hx]

/-- Filtering `S` to entries `< ⊤` preserves admissibility and yields a finite admissible sequence
(Proposition 4.2, `prop:c5:decomposition`). -/
theorem isFiniteAdmissibleSeq_filter_lt_top {S : Multiset ℕ∞} (hS : IsAdmissibleSeq S) :
    IsFiniteAdmissibleSeq (S.filter (· < ⊤)) := by
  intro g hg
  rw [Multiset.mem_filter] at hg
  exact ⟨hS g hg.1, hg.2⟩

/-- Any decomposition `S = T + replicate k ⊤` with `T` finite admissible identifies `T` and `k`
uniquely (Proposition 4.2, `prop:c5:decomposition`). -/
theorem decomp_top_unique {S T : Multiset ℕ∞} {k : ℕ}
    (hEq : S = T + Multiset.replicate k ⊤) (hT : IsFiniteAdmissibleSeq T) :
    T = S.filter (· < ⊤) ∧ k = S.count ⊤ := by
  subst hEq
  have hT_filt : T.filter (· < ⊤) = T :=
    Multiset.filter_eq_self.mpr fun g hg => hT.lt_top hg
  have hrep_filt : (Multiset.replicate k (⊤ : ℕ∞)).filter (· < ⊤) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro g hg
    rw [Multiset.mem_replicate] at hg
    rw [hg.2]
    exact lt_irrefl ⊤
  have hT_not_mem : (⊤ : ℕ∞) ∉ T := fun hmem => lt_irrefl (⊤ : ℕ∞) (hT.lt_top hmem)
  constructor
  · rw [Multiset.filter_add, hT_filt, hrep_filt, add_zero]
  · rw [Multiset.count_add, Multiset.count_eq_zero.mpr hT_not_mem, zero_add,
      Multiset.count_replicate_self]

/-- Existence and uniqueness of the finite--infinite decomposition of an admissible sequence
(Proposition 4.2, `prop:c5:decomposition`). -/
theorem decomp_unique_top {S : Multiset ℕ∞} (hS : IsAdmissibleSeq S) :
    ∃! p : {T : Multiset ℕ∞ // IsFiniteAdmissibleSeq T} × ℕ,
      S = p.1.1 + Multiset.replicate p.2 ⊤ := by
  refine ⟨⟨⟨S.filter (· < ⊤), isFiniteAdmissibleSeq_filter_lt_top hS⟩, S.count ⊤⟩,
    decomp_top_eq S, ?_⟩
  rintro ⟨⟨T, hT⟩, k⟩ hEq
  obtain ⟨rfl, rfl⟩ := decomp_top_unique hEq hT
  rfl

/-- Finite--infinite decomposition (Proposition 4.2, `prop:c5:decomposition`): `S` is realizable
iff its finite part `S.filter (· < ⊤)` is finitely realizable. -/
theorem realizable_iff_finiteRealizable_filter {S : Multiset ℕ∞} :
    Realizable S ↔ FiniteRealizable (S.filter (· < ⊤)) := by
  constructor
  · intro hR
    have hfin : IsFiniteAdmissibleSeq (S.filter (· < ⊤)) :=
      isFiniteAdmissibleSeq_filter_lt_top hR.isAdmissibleSeq
    refine ⟨?_, hfin⟩
    by_cases hcnt : S.count ⊤ = 0
    · have hEq := decomp_top_eq S
      rw [hcnt, Multiset.replicate_zero, add_zero] at hEq
      rwa [← hEq]
    · have htop_mem : (⊤ : ℕ∞) ∈ S := Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
      have hmax : maxSeq S = ⊤ := le_antisymm le_top (le_maxSeq htop_mem)
      have hfilt : S.filter (· < ⊤) = S.filter (· < maxSeq S) := by rw [hmax]
      obtain ⟨n, G, _, hseq⟩ := hR
      rw [hfilt, ← hseq]
      exact realizable_filter_lt_maxSeq G
  · intro hFR
    rw [decomp_top_eq S]
    exact hFR.realizable.add (realizable_replicate_top (S.count ⊤))

end Decomposition

/-! ### 2. Realizability of constant sequences (Proposition 4.3, `prop:c5:constant`) -/

section ConstantSequences

private lemma card_edgeFinset_cycleGraph_succ (n : ℕ) :
    (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  have hsum := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (n + 3), (cycleGraph (n + 3)).degree v = 2 * (n + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  rw [hdeg] at hsum
  omega

private lemma mem_edges_cycle_of_mem_edgeFinset (n : ℕ) {e : Sym2 (Fin (n + 3))}
    (he : e ∈ (cycleGraph (n + 3)).edgeFinset) :
    e ∈ (cycleGraph.cycle n).edges := by
  have hsub : (cycleGraph.cycle n).edges.toFinset ⊆ (cycleGraph (n + 3)).edgeFinset := by
    intro e' he'
    rw [mem_edgeFinset]
    exact (cycleGraph.cycle n).edges_subset_edgeSet (List.mem_toFinset.mp he')
  have hcard_le :
      (cycleGraph (n + 3)).edgeFinset.card ≤ (cycleGraph.cycle n).edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup cycleGraph.isCycle_cycle.edges_nodup,
      Walk.length_edges, cycleGraph.length_cycle, card_edgeFinset_cycleGraph_succ]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
  rw [← heq] at he
  exact List.mem_toFinset.mp he

private lemma fin_neg_one_val (n : ℕ) : (-1 : Fin (n + 3)).val = n + 2 := by
  rw [Fin.val_neg, Fin.val_one]
  simp

private lemma cycleGraph_deleteEdges_potential_step (n : ℕ) (u a b : Fin (n + 3))
    (hadj : ((cycleGraph (n + 3)).deleteEdges {s(u, u + 1)}).Adj a b) :
    (a - (u + 1)).val ≤ (b - (u + 1)).val + 1 := by
  rw [deleteEdges_adj, cycleGraph_adj] at hadj
  rcases hadj with ⟨hab | hba, hne⟩
  · have ha : a = b + 1 := sub_eq_iff_eq_add'.mp hab
    have hb_ne : (b - (u + 1)).val ≠ n + 2 := by
      intro hval
      have hbu : b - (u + 1) = -1 := by
        apply Fin.ext
        rw [hval, fin_neg_one_val]
      have hb_eq : b = u := by
        have h1 := congrArg (· + (u + 1)) hbu
        simpa [sub_add_cancel] using h1
      have ha_eq : a = u + 1 := by rw [ha, hb_eq]
      apply hne
      rw [Set.mem_singleton_iff, ha_eq, hb_eq, Sym2.eq_swap]
    have hlt : (b - (u + 1)).val + 1 < n + 3 := by
      have := (b - (u + 1)).isLt
      omega
    have ha_eq_sub : a - (u + 1) = (b - (u + 1)) + 1 := by
      rw [ha, add_sub_right_comm]
    rw [ha_eq_sub, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hlt]
  · have hb : b = a + 1 := sub_eq_iff_eq_add'.mp hba
    have ha_ne : (a - (u + 1)).val ≠ n + 2 := by
      intro hval
      have hau : a - (u + 1) = -1 := by
        apply Fin.ext
        rw [hval, fin_neg_one_val]
      have ha_eq : a = u := by
        have h1 := congrArg (· + (u + 1)) hau
        simpa [sub_add_cancel] using h1
      have hb_eq : b = u + 1 := by rw [hb, ha_eq]
      apply hne
      rw [Set.mem_singleton_iff, ha_eq, hb_eq]
    have hlt : (a - (u + 1)).val + 1 < n + 3 := by
      have := (a - (u + 1)).isLt
      omega
    have hb_eq_sub : b - (u + 1) = (a - (u + 1)) + 1 := by
      rw [hb, add_sub_right_comm]
    rw [hb_eq_sub, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hlt]
    omega

private lemma cycleGraph_deleteEdges_walk_potential (n : ℕ) (u : Fin (n + 3))
    {x y : Fin (n + 3)} (p : ((cycleGraph (n + 3)).deleteEdges {s(u, u + 1)}).Walk x y) :
    (x - (u + 1)).val ≤ (y - (u + 1)).val + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hstep := cycleGraph_deleteEdges_potential_step n u a b hadj
    rw [Walk.length_cons]
    omega

private lemma le_edgeGirth_cycleGraph_succ (n : ℕ) (u : Fin (n + 3)) :
    ((n + 3 : ℕ) : ℕ∞) ≤ edgeGirth (cycleGraph (n + 3)) s(u, u + 1) := by
  have hadj : (cycleGraph (n + 3)).Adj u (u + 1) := by
    rw [cycleGraph_adj]
    right
    exact add_sub_cancel_left u 1
  rw [edgeGirth_eq_one_add_edist_deleteEdges hadj]
  by_cases htop : ((cycleGraph (n + 3)).deleteEdges {s(u, u + 1)}).edist u (u + 1) = ⊤
  · simp [htop]
  · obtain ⟨p, _, hplen⟩ := (reachable_of_edist_ne_top htop).exists_path_of_dist
    have hcoe :
        (p.length : ℕ∞) =
          ((cycleGraph (n + 3)).deleteEdges {s(u, u + 1)}).edist u (u + 1) := by
      rw [hplen]
      exact (reachable_of_edist_ne_top htop).coe_dist_eq_edist
    have hpot := cycleGraph_deleteEdges_walk_potential n u p
    have hu_val : (u - (u + 1)).val = n + 2 := by
      have hsub : u - (u + 1) = (-1 : Fin (n + 3)) := by
        rw [← sub_sub, sub_self, zero_sub]
      rw [hsub, fin_neg_one_val]
    have hu1_val : (u + 1 - (u + 1)).val = 0 := by simp
    rw [hu_val, hu1_val, zero_add] at hpot
    rw [← hcoe]
    norm_cast
    omega

private lemma edgeGirth_cycleGraph_succ (n : ℕ) {e : Sym2 (Fin (n + 3))}
    (he : e ∈ (cycleGraph (n + 3)).edgeFinset) :
    edgeGirth (cycleGraph (n + 3)) e = ((n + 3 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hmem := mem_edges_cycle_of_mem_edgeFinset n he
    have hle := edgeGirth_le_length cycleGraph.isCycle_cycle hmem
    rwa [cycleGraph.length_cycle] at hle
  · induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, cycleGraph_adj] at he
      rcases he with hxy | hyx
      · have hx : x = y + 1 := sub_eq_iff_eq_add'.mp hxy
        rw [hx, Sym2.eq_swap]
        exact le_edgeGirth_cycleGraph_succ n y
      · have hy : y = x + 1 := sub_eq_iff_eq_add'.mp hyx
        rw [hy]
        exact le_edgeGirth_cycleGraph_succ n x

/-- Every edge of `cycleGraph g` (`g ≥ 3`) has edge-girth `g` (Proposition 4.3,
`prop:c5:constant`). -/
theorem edgeGirth_cycleGraph {g : ℕ} (hg : 3 ≤ g) {e : Sym2 (Fin g)}
    (he : e ∈ (cycleGraph g).edgeSet) :
    edgeGirth (cycleGraph g) e = (g : ℕ∞) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  exact edgeGirth_cycleGraph_succ n (mem_edgeFinset.mpr he)

/-- For `g ≥ 3`, the edge-girth sequence of `cycleGraph g` consists of `g` copies of `g`
(Proposition 4.3, `prop:c5:constant`). -/
theorem edgeGirthSeq_cycleGraph {g : ℕ} (hg : 3 ≤ g) :
    edgeGirthSeq (cycleGraph g) = Multiset.replicate g (g : ℕ∞) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [edgeGirthSeq_eq_map (cycleGraph (n + 3))]
  have hconst :
      (cycleGraph (n + 3)).edgeFinset.val.map (edgeGirth (cycleGraph (n + 3))) =
        (cycleGraph (n + 3)).edgeFinset.val.map (fun _ => ((n + 3 : ℕ) : ℕ∞)) :=
    Multiset.map_congr rfl fun e he => edgeGirth_cycleGraph_succ n he
  rw [hconst, Multiset.map_const', Finset.card_val, card_edgeFinset_cycleGraph_succ n]

/-- For `g ≥ 3`, `replicate g g` is finitely realizable, witnessed by `cycleGraph g`
(Proposition 4.3, `prop:c5:constant`). -/
theorem finiteRealizable_replicate_self {g : ℕ} (hg : 3 ≤ g) :
    FiniteRealizable (Multiset.replicate g (g : ℕ∞)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← edgeGirthSeq_cycleGraph hg]
    exact realizable_of_connected (connected_cycleGraph_add_one (n := m + 2))
  · rw [Multiset.mem_replicate] at hx
    rw [hx.2]
    exact ⟨Nat.cast_le.mpr hg, ENat.natCast_lt_top (m + 3)⟩

/-- For `g ≥ 3` and any `n : ℕ`, `replicate (n * g) g` is finitely realizable
(Proposition 4.3, `prop:c5:constant`). -/
theorem finiteRealizable_replicate_mul {g : ℕ} (hg : 3 ≤ g) (n : ℕ) :
    FiniteRealizable (Multiset.replicate (n * g) (g : ℕ∞)) := by
  induction n with
  | zero =>
    rw [zero_mul, Multiset.replicate_zero]
    exact empty_finiteRealizable
  | succ n ih =>
    rw [Nat.succ_mul, Multiset.replicate_add]
    exact ih.add (finiteRealizable_replicate_self hg)

private lemma finiteRealizable_replicate_add_of_range {g m m' : ℕ} (hg : 3 ≤ g)
    (hm : 1 ≤ m) (hFR : FiniteRealizable (Multiset.replicate m (g : ℕ∞)))
    (hm'_lo : (g + 1) / 2 ≤ m') (hm'_hi : m' ≤ g) :
    FiniteRealizable (Multiset.replicate (m + m') (g : ℕ∞)) := by
  classical
  obtain ⟨n, G, hconn, hseq⟩ := hFR.realizable
  have : Fintype G.edgeSet := Fintype.ofFinite _
  let S : Multiset ℕ∞ := Multiset.replicate m (g : ℕ∞)
  have hne : S ≠ 0 := by
    rw [← Multiset.card_pos, Multiset.card_replicate]
    exact hm
  have hmax : maxSeq S ≤ (g : ℕ∞) := by
    rw [maxSeq_replicate hm]
  have hm'1 : 1 ≤ m' := by omega
  have hdist_pair : ∃ v v' : Fin n, G.dist v v' = g - m' := by
    rcases eq_or_lt_of_le hm'_hi with rfl | hm'_lt
    · obtain ⟨v⟩ := hconn.nonempty
      exact ⟨v, v, by simp⟩
    · have hcard : G.edgeFinset.card = m := by
        rw [← card_edgeGirthSeq G, hseq, Multiset.card_replicate]
      have hpos : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hpos
      have heg : edgeGirth G e = (g : ℕ∞) := by
        have hmem : edgeGirth G e ∈ edgeGirthSeq G := by
          rw [edgeGirthSeq_eq_map G, Multiset.mem_map]
          exact ⟨e, he, rfl⟩
        rw [hseq, Multiset.mem_replicate] at hmem
        exact hmem.2
      obtain ⟨u, C, hC, heC, hlen⟩ :=
        exists_isCycle_edgeGirth_eq (by rw [heg]; exact ENat.natCast_ne_top g)
      have hClen : C.length = g := by
        rw [heg] at hlen
        exact Nat.cast_injective hlen
      have hk1 : 1 ≤ g - m' := by omega
      have hk2 : g - m' ≤ C.length / 2 := by rw [hClen]; omega
      obtain ⟨v₁, _, v₂, _, _, hdist⟩ :=
        exists_dist_eq_of_realizing_cycle hC heC hlen hk1 hk2
      exact ⟨v₁, v₂, hdist⟩
  obtain ⟨v, v', hdist⟩ := hdist_pair
  rw [Multiset.replicate_add]
  exact finiteRealizable_add_replicate_of_dist hconn hseq hne hFR.isFiniteAdmissibleSeq
    hmax hm'1 hm'_hi hdist

private lemma finiteRealizable_replicate_necessity {g m : ℕ}
    (hFR : FiniteRealizable (Multiset.replicate m (g : ℕ∞))) :
    m = 0 ∨ m = g ∨ (3 * g + 1) / 2 ≤ m := by
  classical
  by_contra hnot
  have hm1 : 1 ≤ m := by omega
  have hm_ne : m ≠ g := by omega
  have hm_lt : m < (3 * g + 1) / 2 := by omega
  obtain ⟨n, G, _, hseq⟩ := hFR.realizable
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have hm_card : G.edgeFinset.card = m := by
    rw [← card_edgeGirthSeq G, hseq, Multiset.card_replicate]
  have hedge_g : ∀ e ∈ G.edgeFinset, edgeGirth G e = (g : ℕ∞) := by
    intro e he
    have hmem : edgeGirth G e ∈ edgeGirthSeq G := by
      rw [edgeGirthSeq_eq_map G, Multiset.mem_map]
      exact ⟨e, he, rfl⟩
    rw [hseq, Multiset.mem_replicate] at hmem
    exact hmem.2
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
  have he₁_g : edgeGirth G e₁ = (g : ℕ∞) := hedge_g e₁ he₁
  obtain ⟨u₁, C₁, hC₁, he₁C₁, hlen₁⟩ :=
    exists_isCycle_edgeGirth_eq (by rw [he₁_g]; exact ENat.natCast_ne_top g)
  have hC₁_len : C₁.length = g := by
    rw [he₁_g] at hlen₁
    exact Nat.cast_injective hlen₁
  have hC₁_sub : C₁.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    exact C₁.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hC₁_card : C₁.edges.toFinset.card = g := by
    rw [List.toFinset_card_of_nodup hC₁.edges_nodup, Walk.length_edges, hC₁_len]
  have hg_le_m : g ≤ m := by
    rw [← hm_card, ← hC₁_card]
    exact Finset.card_le_card hC₁_sub
  have hg_lt_m : g < m := lt_of_le_of_ne hg_le_m hm_ne.symm
  have hex_e₂ : ∃ e₂ ∈ G.edgeFinset, e₂ ∉ C₁.edges.toFinset := by
    by_contra hsub
    push Not at hsub
    have hle := Finset.card_le_card hsub
    rw [hm_card, hC₁_card] at hle
    omega
  obtain ⟨e₂, he₂, he₂_not⟩ := hex_e₂
  have he₂_not_edges : e₂ ∉ C₁.edges := fun h => he₂_not (List.mem_toFinset.mpr h)
  have he₂_g : edgeGirth G e₂ = (g : ℕ∞) := hedge_g e₂ he₂
  obtain ⟨u₂, C₂, hC₂, he₂C₂, hlen₂⟩ :=
    exists_isCycle_edgeGirth_eq (by rw [he₂_g]; exact ENat.natCast_ne_top g)
  have hC₂_len : C₂.length = g := by
    rw [he₂_g] at hlen₂
    exact Nat.cast_injective hlen₂
  have hC₂_sub : C₂.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    exact C₂.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hC₂_card : C₂.edges.toFinset.card = g := by
    rw [List.toFinset_card_of_nodup hC₂.edges_nodup, Walk.length_edges, hC₂_len]
  have hoverlap : (C₁.edges.toFinset ∩ C₂.edges.toFinset).card ≤ g / 2 :=
    card_inter_edges_le_half_of_realizing hC₁ hC₂ hC₁_len hC₂_len he₂C₂ he₂_not_edges he₂_g
  have hunion_card :
      (C₁.edges.toFinset ∪ C₂.edges.toFinset).card ≤ m := by
    rw [← hm_card]
    exact Finset.card_le_card (Finset.union_subset hC₁_sub hC₂_sub)
  have hinc_exc := Finset.card_union_add_card_inter C₁.edges.toFinset C₂.edges.toFinset
  rw [hC₁_card, hC₂_card] at hinc_exc
  omega

/-- Characterization of realizable constant sequences (Proposition 4.3, `prop:c5:constant`):
for `g ≥ 3` and `m : ℕ`, `replicate m g` is finitely realizable iff `m = 0`, `m = g`, or
`⌈3g/2⌉ ≤ m`. -/
theorem finiteRealizable_replicate_iff {g m : ℕ} (hg : 3 ≤ g) :
    FiniteRealizable (Multiset.replicate m (g : ℕ∞)) ↔ m = 0 ∨ m = g ∨ (3 * g + 1) / 2 ≤ m := by
  constructor
  · exact finiteRealizable_replicate_necessity
  · rintro (rfl | rfl | hm_ge)
    · rw [Multiset.replicate_zero]
      exact empty_finiteRealizable
    · exact finiteRealizable_replicate_self hg
    · let n := m / g
      let s := m % g
      have hdecomp : n * g + s = m := by
        simpa [Nat.mul_comm] using Nat.div_add_mod m g
      have hs_lt : s < g := Nat.mod_lt m (by omega)
      have hgm : g ≤ m := by omega
      have hn1 : 1 ≤ n := Nat.div_pos hgm (by omega)
      rcases eq_or_ne s 0 with hs0 | hs_pos
      · have hm_eq : n * g = m := by omega
        rw [← hm_eq]
        exact finiteRealizable_replicate_mul hg n
      · by_cases hs_half : (g + 1) / 2 ≤ s
        · have hFR_ng := finiteRealizable_replicate_mul hg n
          have h1 : 1 ≤ n * g := by
            calc 1 ≤ 1 * 3 := by decide
              _ ≤ n * g := Nat.mul_le_mul hn1 hg
          rw [← hdecomp]
          exact finiteRealizable_replicate_add_of_range hg h1 hFR_ng hs_half (by omega)
        · have hs_lt_half : s < (g + 1) / 2 := by omega
          have hn2 : 2 ≤ n := by
            by_contra hn_lt
            have hn_eq : n = 1 := by omega
            have hgs : g + s = m := by simpa [hn_eq] using hdecomp
            omega
          have hFR_prev := finiteRealizable_replicate_mul hg (n - 1)
          have hprev1 : 1 ≤ (n - 1) * g := by
            calc 1 ≤ 1 * 3 := by decide
              _ ≤ (n - 1) * g := Nat.mul_le_mul (by omega) hg
          have hstep1 :=
            finiteRealizable_replicate_add_of_range hg hprev1 hFR_prev le_rfl (by omega)
          have hm1_pos : 1 ≤ (n - 1) * g + (g + 1) / 2 := by omega
          have hstep2 :=
            finiteRealizable_replicate_add_of_range hg hm1_pos hstep1
              (m' := g / 2 + s) (by omega) (by omega)
          have hsum_eq : (n - 1) * g + (g + 1) / 2 + (g / 2 + s) = m := by
            have hmul : (n - 1) * g + g = n * g := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hn1]
            omega
          rwa [hsum_eq] at hstep2

end ConstantSequences

end Papers.arxiv_2607_25629
