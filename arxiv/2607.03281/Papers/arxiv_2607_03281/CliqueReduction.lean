module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kaibel, Petra Mutzel,
   "Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)", arXiv:2607.03281,
   https://arxiv.org/abs/2607.03281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2607_03281.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Degree Vertex Removal and Same-Neighborhood Clique Reduction

Formalizes Section 4 (low-degree vertex removal) and Section 4.1 (*Cliques with a small
Neighbourhood*, `theorem:max_cut_cliques`) of Michael Kaibel and Petra Mutzel,
*Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)* (`arXiv:2607.03281`).

## Main definitions

* `lowDegreeReduction`: deletes a vertex `v` of degree `< k` with nonnegative incident edge
  weights (Section 4).
* `completeWeightedGraph`: complete graph on `S` with uniform edge weight `c`.
* `IsBalancedPartition`: equitable `k`-partitions whose color class sizes lie in
  `{⌊|S|/k⌋, ⌈|S|/k⌉}` (Section 4.1).
* `cliqueReducedGraph`, `cliqueReduction`: deletes a clique `V_C` and decreases all pairwise
  weights inside `N_G(V_C)` by `c` (Section 4.1).

## Main results

* `lowDegreeReduction_isReduction` and `lowDegreeReduction_isOptimalityPreserving`: strict
  reduction and optimality preservation for low-degree vertices (Section 4).
* `completeWeightedGraph_isOptimalKCut_of_balanced`: balanced `k`-partitions maximize the
  `k`-cut on positive unit-weight cliques (Section 4.1).
* `exists_balanced_extension_of_card_le_ceil`: extending any `k`-partition of `B` to a balanced
  `k`-partition of `A ∪ B` whenever `|B| ≤ ⌈|A ∪ B| / k⌉`.
* `cliqueReduction_isReduction` and `same_neighbourhood_clique_isOptimalityPreserving`:
  **Theorem (`theorem:max_cut_cliques`)**.
-/

public section

namespace Papers.arxiv_2607_03281

/-! ### Low-Degree Vertex Removal (Section 4) -/

section LowDegree

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- Given a `k`-partition `p'` on `G[V \ {v}]` where `d_G(v) < k`, choose a color not used by any
neighbor of `v` and extend `p'` to `G.verts`. -/
noncomputable def extendLowDegree (G : WeightedGraph V) (v : V)
    (hdeg : G.degree v < k) (p' : KPartition (G.inducedSubgraph (G.verts.erase v)).verts k) :
    KPartition G.verts k := by
  classical
  have hverts : (G.inducedSubgraph (G.verts.erase v)).verts = G.verts.erase v :=
    G.inducedSubgraph_verts _
  have hsub : G.neighborFinset v ⊆ (G.inducedSubgraph (G.verts.erase v)).verts := by
    rw [hverts]
    intro u hu
    rw [WeightedGraph.mem_neighborFinset] at hu
    exact Finset.mem_erase.mpr ⟨hu.ne.symm, (G.adj_mem_verts hu).2⟩
  let used : Finset (Fin k) :=
    (G.neighborFinset v).attach.image (fun u => p' ⟨u.1, hsub u.2⟩)
  have hcard : used.card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc
      used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = G.degree v := by rw [Finset.card_attach, WeightedGraph.degree_eq]
      _ < k := hdeg
  have hne : (Finset.univ \ used).Nonempty := Finset.sdiff_nonempty.mpr (fun h => by
    have := Finset.card_le_card h; omega)
  let c : Fin k := hne.choose
  exact fun x =>
    if hx : x.1 = v then c
    else p' ⟨x.1, hverts.symm ▸ Finset.mem_erase.mpr ⟨hx, x.2⟩⟩

theorem extendLowDegree_ne_neighbor (G : WeightedGraph V) (v : V) (hv : v ∈ G.verts)
    (hdeg : G.degree v < k) (p' : KPartition (G.inducedSubgraph (G.verts.erase v)).verts k)
    {u : V} (hadj : G.graph.Adj v u) :
    extendLowDegree G v hdeg p' ⟨v, hv⟩ ≠
      extendLowDegree G v hdeg p' ⟨u, (G.adj_mem_verts hadj).2⟩ := by
  classical
  have hne : u ≠ v := hadj.ne.symm
  have hverts : (G.inducedSubgraph (G.verts.erase v)).verts = G.verts.erase v :=
    G.inducedSubgraph_verts _
  have hsub : G.neighborFinset v ⊆ (G.inducedSubgraph (G.verts.erase v)).verts := by
    rw [hverts]
    intro w hw
    rw [WeightedGraph.mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨hw.ne.symm, (G.adj_mem_verts hw).2⟩
  unfold extendLowDegree
  simp only [↓reduceDIte, hne]
  intro hEq
  have hcard :
      ((G.neighborFinset v).attach.image (fun w => p' ⟨w.1, hsub w.2⟩)).card <
        (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = G.degree v := by rw [Finset.card_attach, WeightedGraph.degree_eq]
      _ < k := hdeg
  have hnonempty :
      (Finset.univ \ (G.neighborFinset v).attach.image (fun w => p' ⟨w.1, hsub w.2⟩)).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => by have := Finset.card_le_card h; omega)
  have hmem := hnonempty.choose_spec
  rw [Finset.mem_sdiff] at hmem
  apply hmem.2
  rw [hEq]
  refine Finset.mem_image.mpr ⟨⟨u, WeightedGraph.mem_neighborFinset.mpr hadj⟩,
    Finset.mem_attach _ _, rfl⟩

/-- The data transformation removing a vertex `v` of degree `< k` (Section 4). -/
noncomputable def lowDegreeReduction (G : WeightedGraph V) (v : V) (hdeg : G.degree v < k) :
    DataTransformation V k G where
  target := G.inducedSubgraph (G.verts.erase v)
  reconstruct := extendLowDegree G v hdeg

theorem lowDegreeReduction_target (G : WeightedGraph V) (v : V) (hdeg : G.degree v < k) :
    (lowDegreeReduction (k := k) G v hdeg).target = G.inducedSubgraph (G.verts.erase v) := by
  rfl

theorem lowDegreeReduction_isReduction (G : WeightedGraph V) {v : V} (hv : v ∈ G.verts)
    (hdeg : G.degree v < k) :
    (lowDegreeReduction (k := k) G v hdeg).IsReduction := by
  rw [DataTransformation.isReduction_iff]
  left
  change (G.inducedSubgraph (G.verts.erase v)).verts.card < G.verts.card
  rw [WeightedGraph.inducedSubgraph_verts]
  exact Finset.card_erase_lt_of_mem hv

/-- Removing a vertex `v` with `d_G(v) < k` and nonnegative (in particular, positive) incident
edge weights is an optimality-preserving data reduction (Section 4). -/
theorem lowDegreeReduction_isOptimalityPreserving (G : WeightedGraph V) {v : V}
    (hv : v ∈ G.verts) (hdeg : G.degree v < k)
    (hpos : ∀ e ∈ G.incidentEdges v, 0 ≤ G.weight e) :
    (lowDegreeReduction (k := k) G v hdeg).IsOptimalityPreserving := by
  classical
  rw [DataTransformation.isOptimalityPreserving_iff]
  intro p' hp'
  let G' : WeightedGraph V := G.inducedSubgraph (G.verts.erase v)
  have hsub_G' : G'.verts ⊆ G.verts := by
    rw [WeightedGraph.inducedSubgraph_verts]
    exact Finset.erase_subset v G.verts
  have hcut : ∀ q : KPartition G.verts k,
      G.cutWeight q =
        G'.cutWeight (q.restrictSub hsub_G') +
          G.edgeSetWeight (G.cutEdges q ∩ G.incidentEdges v) := by
    intro q
    rw [WeightedGraph.cutWeight_eq, WeightedGraph.cutWeight_eq, WeightedGraph.edgeSetWeight_eq]
    have hdisj : Disjoint (G'.cutEdges (q.restrictSub hsub_G'))
        (G.cutEdges q ∩ G.incidentEdges v) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at he1
      rw [Finset.mem_inter, WeightedGraph.mem_incidentEdges] at he2
      rcases he1 with ⟨a, b, rfl, hadj, _⟩
      have ha : a.1 ≠ v := (Finset.mem_erase.mp (le_of_eq (G.inducedSubgraph_verts _) a.2)).1
      have hb : b.1 ≠ v := (Finset.mem_erase.mp (le_of_eq (G.inducedSubgraph_verts _) b.2)).1
      rcases Sym2.mem_iff.mp he2.2.2 with h | h
      · exact ha h.symm
      · exact hb h.symm
    have hunion : G.cutEdges q =
        G'.cutEdges (q.restrictSub hsub_G') ∪ (G.cutEdges q ∩ G.incidentEdges v) := by
      ext e
      rw [Finset.mem_union, Finset.mem_inter, WeightedGraph.mem_cutEdges,
        WeightedGraph.mem_cutEdges, WeightedGraph.mem_incidentEdges,
        WeightedGraph.isCutEdge_iff, WeightedGraph.isCutEdge_iff]
      constructor
      · rintro ⟨a, b, rfl, hadj, hne⟩
        by_cases hvab : v ∈ s(a.1, b.1)
        · exact Or.inr ⟨⟨a, b, rfl, hadj, hne⟩, hadj, hvab⟩
        · left
          have ha : a.1 ≠ v := fun h => hvab (h ▸ Sym2.mem_mk_left a.1 b.1)
          have hb : b.1 ≠ v := fun h => hvab (h ▸ Sym2.mem_mk_right a.1 b.1)
          have ha' : a.1 ∈ G'.verts := by
            rw [WeightedGraph.inducedSubgraph_verts]; exact Finset.mem_erase.mpr ⟨ha, a.2⟩
          have hb' : b.1 ∈ G'.verts := by
            rw [WeightedGraph.inducedSubgraph_verts]; exact Finset.mem_erase.mpr ⟨hb, b.2⟩
          refine ⟨⟨a.1, ha'⟩, ⟨b.1, hb'⟩, rfl, ?_, hne⟩
          rw [WeightedGraph.inducedSubgraph_adj]
          exact ⟨Finset.mem_erase.mpr ⟨ha, a.2⟩, Finset.mem_erase.mpr ⟨hb, b.2⟩, hadj⟩
      · rintro (⟨a, b, rfl, hadj', hne⟩ | ⟨hcut, _⟩)
        · rw [WeightedGraph.inducedSubgraph_adj] at hadj'
          exact ⟨⟨a.1, hsub_G' a.2⟩, ⟨b.1, hsub_G' b.2⟩, rfl, hadj'.2.2, hne⟩
        · exact hcut
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at he
    rcases he with ⟨a, b, rfl, hadj', _⟩
    rw [WeightedGraph.inducedSubgraph_adj] at hadj'
    exact (G.inducedSubgraph_weight_of_adj hadj'.1 hadj'.2.1 hadj'.2.2).symm
  let p := extendLowDegree G v hdeg p'
  have hp_rest : p.restrictSub hsub_G' = p' := by
    funext x
    have hxmem : x.1 ∈ G.verts.erase v := le_of_eq (G.inducedSubgraph_verts _) x.2
    have hx : x.1 ≠ v := (Finset.mem_erase.mp hxmem).1
    simp [p, extendLowDegree, hx]
  have hp_inc : G.cutEdges p ∩ G.incidentEdges v = G.incidentEdges v := by
    rw [Finset.inter_eq_right]
    intro e he
    rw [WeightedGraph.mem_incidentEdges] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.graph.Adj a b := he.1
      rcases Sym2.mem_iff.mp he.2 with hva | hvb
      · subst hva
        rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff]
        exact ⟨⟨v, hv⟩, ⟨b, (G.adj_mem_verts hadj).2⟩, rfl, hadj,
          extendLowDegree_ne_neighbor G v hv hdeg p' hadj⟩
      · subst hvb
        rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff]
        exact ⟨⟨a, (G.adj_mem_verts hadj).1⟩, ⟨v, hv⟩, rfl, hadj,
          (extendLowDegree_ne_neighbor G v hv hdeg p' hadj.symm).symm⟩
  rw [WeightedGraph.isOptimalKCut_iff]
  intro q
  change G.cutWeight q ≤ G.cutWeight p
  rw [hcut q, hcut p, hp_rest, hp_inc]
  refine add_le_add ((WeightedGraph.isOptimalKCut_iff G' p').mp hp' _) ?_
  rw [WeightedGraph.edgeSetWeight_eq, WeightedGraph.edgeSetWeight_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun e he _ => hpos e he)

end LowDegree

/-! ### Cliques with a Small Neighborhood (Section 4.1, Theorem `theorem:max_cut_cliques`) -/

section CliqueReduction

variable {V : Type*} {k : ℕ}

/-- The complete graph on vertex set `S` with uniform edge weight `c` on all distinct pairs. -/
noncomputable def completeWeightedGraph (S : Finset V) (c : ℝ) : WeightedGraph V where
  verts := S
  graph :=
    { Adj := fun u v => u ∈ S ∧ v ∈ S ∧ u ≠ v
      symm := ⟨fun _ _ ⟨hu, hv, hne⟩ => ⟨hv, hu, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hne⟩ => hne rfl⟩ }
  adj_mem_verts := fun _ _ ⟨hu, hv, _⟩ => ⟨hu, hv⟩
  weight := by
    classical
    exact fun e => if (∀ x ∈ e, x ∈ S) ∧ ¬ e.IsDiag then c else 0
  weight_eq_zero_of_not_mem := by
    classical
    intro e he
    split_ifs with h
    · exfalso
      apply he
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨h.1 u (Sym2.mem_mk_left u v), h.1 v (Sym2.mem_mk_right u v),
          by simpa [Sym2.mk_isDiag_iff] using h.2⟩
    · rfl

@[simp]
theorem completeWeightedGraph_verts (S : Finset V) (c : ℝ) :
    (completeWeightedGraph S c).verts = S := by
  rfl

@[simp]
theorem completeWeightedGraph_adj {S : Finset V} {c : ℝ} {u v : V} :
    (completeWeightedGraph S c).graph.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  rfl

theorem completeWeightedGraph_weight_of_mem {S : Finset V} {c : ℝ} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    (completeWeightedGraph S c).weight s(u, v) = c := by
  classical
  change (if (∀ x ∈ s(u, v), x ∈ S) ∧ ¬ (s(u, v) : Sym2 V).IsDiag then c else 0) = c
  have hcond : (∀ x ∈ s(u, v), x ∈ S) ∧ ¬ (s(u, v) : Sym2 V).IsDiag := by
    refine ⟨fun x hx => ?_, by simpa [Sym2.mk_isDiag_iff] using hne⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  simp [hcond]

/-- A `k`-partition `p` of `S` is balanced (equitable) if every color class has size in
`{⌊|S|/k⌋, ⌈|S|/k⌉}` (Section 4.1). -/
def IsBalancedPartition {S : Finset V} (p : KPartition S k) : Prop :=
  ∀ i : Fin k,
    S.card / k ≤ (p.colorClass S Finset.Subset.rfl i).card ∧
      (p.colorClass S Finset.Subset.rfl i).card ≤ (S.card + k - 1) / k

private theorem two_mul_card_uncutEdges_complete {S : Finset V} (c : ℝ)
    (p : KPartition (completeWeightedGraph S c).verts k) :
    2 * ((completeWeightedGraph S c).uncutEdges p).card =
      ∑ i : Fin k,
        (p.colorClass S (le_of_eq (completeWeightedGraph_verts S c).symm) i).card *
          ((p.colorClass S (le_of_eq (completeWeightedGraph_verts S c).symm) i).card - 1) := by
  classical
  let K := completeWeightedGraph S c
  have hKv : K.verts = S := completeWeightedGraph_verts S c
  let pS : KPartition S k := p.restrictSub (le_of_eq hKv.symm)
  let pairs : Finset (V × V) :=
    S.offDiag.filter (fun x => ∃ (h1 : x.1 ∈ S) (h2 : x.2 ∈ S), pS ⟨x.1, h1⟩ = pS ⟨x.2, h2⟩)
  have hpairs_eq : pairs.card = 2 * (K.uncutEdges p).card := by
    have hmap : ∀ e ∈ K.uncutEdges p,
        (pairs.filter (fun x => s(x.1, x.2) = e)).card = 2 := by
      intro e he
      rw [WeightedGraph.mem_uncutEdges] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : u ∈ S ∧ v ∈ S ∧ u ≠ v := he.1
        have hpeq : pS ⟨u, hadj.1⟩ = pS ⟨v, hadj.2.1⟩ := by
          by_contra hne
          exact he.2 (WeightedGraph.isCutEdge_iff.mpr
            ⟨⟨u, hKv.symm ▸ hadj.1⟩, ⟨v, hKv.symm ▸ hadj.2.1⟩, rfl, hadj, hne⟩)
        have hfilt : pairs.filter (fun x => s(x.1, x.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            pairs, Finset.mem_offDiag, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩
            exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hadj.1, hadj.2.1, hadj.2.2⟩, hadj.1, hadj.2.1, hpeq⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hadj.2.1, hadj.1, hadj.2.2.symm⟩, hadj.2.1, hadj.1, hpeq.symm⟩,
                Or.inr ⟨rfl, rfl⟩⟩
        rw [hfilt, Finset.card_pair]
        intro h
        exact hadj.2.2 (congrArg Prod.fst h)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x : V × V => s(x.1, x.2))
      (s := pairs) (t := K.uncutEdges p) (fun x hx => by
        rw [Finset.mem_coe] at hx ⊢
        rw [Finset.mem_filter, Finset.mem_offDiag] at hx
        rcases hx with ⟨⟨h1, h2, hne⟩, _, _, hpeq⟩
        rw [WeightedGraph.mem_uncutEdges, WeightedGraph.isCutEdge_iff]
        refine ⟨⟨h1, h2, hne⟩, ?_⟩
        rintro ⟨a, b, heq, _, hne'⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1' : a = ⟨x.1, hKv.symm ▸ h1⟩ := Subtype.ext ha.symm
          have h2' : b = ⟨x.2, hKv.symm ▸ h2⟩ := Subtype.ext hb.symm
          exact hne' (h1' ▸ h2' ▸ hpeq)
        · have h1' : a = ⟨x.2, hKv.symm ▸ h2⟩ := Subtype.ext hb.symm
          have h2' : b = ⟨x.1, hKv.symm ▸ h1⟩ := Subtype.ext ha.symm
          exact hne' (h1' ▸ h2' ▸ hpeq.symm))
    rw [hfib, Finset.sum_congr rfl hmap, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hpairs_eq]
  have hpart : pairs = Finset.univ.biUnion (fun i : Fin k =>
      (p.colorClass S (le_of_eq hKv.symm) i).offDiag) := by
    ext ⟨a, b⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_univ,
      true_and, KPartition.mem_colorClass_iff]
    constructor
    · rintro ⟨⟨ha, hb, hne⟩, _, _, hpeq⟩
      exact ⟨pS ⟨a, ha⟩, ⟨ha, rfl⟩, ⟨hb, hpeq.symm⟩, hne⟩
    · rintro ⟨i, ⟨ha, hpa⟩, ⟨hb, hpb⟩, hne⟩
      exact ⟨⟨ha, hb, hne⟩, ha, hb, hpa.trans hpb.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    rw [Finset.mem_offDiag, KPartition.mem_colorClass_iff] at h1 h2
    rcases h1.1 with ⟨ha, hpa⟩
    rcases h2.1 with ⟨_, hpa'⟩
    exact hij (hpa.symm.trans hpa')

private theorem sum_colorClass_card {T S : Finset V} (hS : S ⊆ T) (p : KPartition T k) :
    ∑ i : Fin k, (p.colorClass S hS i).card = S.card := by
  classical
  have hunion : S = Finset.univ.biUnion (fun i : Fin k => p.colorClass S hS i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, KPartition.mem_colorClass_iff]
    exact ⟨fun hx => ⟨p ⟨x, hS hx⟩, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  conv_rhs => rw [hunion]
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [KPartition.mem_colorClass_iff] at h1 h2
  rcases h1 with ⟨hx, hpi⟩
  rcases h2 with ⟨_, hpj⟩
  exact hij (hpi.symm.trans hpj)

private theorem nat_mul_pred_ge_linear (m a : ℕ) :
    (2 * (a : ℤ)) * (m : ℤ) - (a : ℤ) * ((a : ℤ) + 1) ≤ (m : ℤ) * ((m : ℤ) - 1) := by
  have h : 0 ≤ ((m : ℤ) - (a : ℤ)) * ((m : ℤ) - ((a : ℤ) + 1)) := by
    by_cases hm : (m : ℤ) ≤ (a : ℤ)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by omega) (by omega)
  linarith

/-- On a positive unit-weight clique, every balanced `k`-partition is an optimal Maximum `k`-Cut
solution (Section 4.1). -/
theorem completeWeightedGraph_isOptimalKCut_of_balanced {S : Finset V} {c : ℝ} (hc : 0 < c)
    (hk : 0 < k) (p : KPartition (completeWeightedGraph S c).verts k)
    (hp : IsBalancedPartition (p.restrictSub (le_of_eq (completeWeightedGraph_verts S c).symm))) :
    (completeWeightedGraph S c).IsOptimalKCut p := by
  rw [WeightedGraph.isOptimalKCut_iff_min_uncutWeight]
  intro q
  have hKv : (completeWeightedGraph S c).verts = S := completeWeightedGraph_verts S c
  have huncut : ∀ r : KPartition (completeWeightedGraph S c).verts k,
      (completeWeightedGraph S c).uncutWeight r =
        (((completeWeightedGraph S c).uncutEdges r).card : ℝ) * c := by
    intro r
    rw [WeightedGraph.uncutWeight_eq]
    have hconst : ∀ e ∈ (completeWeightedGraph S c).uncutEdges r,
        (completeWeightedGraph S c).weight e = c := by
      intro e he
      rw [WeightedGraph.mem_uncutEdges] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : u ∈ S ∧ v ∈ S ∧ u ≠ v := he.1
        exact completeWeightedGraph_weight_of_mem hadj.1 hadj.2.1 hadj.2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [huncut p, huncut q]
  refine mul_le_mul_of_nonneg_right ?_ hc.le
  exact_mod_cast (show ((completeWeightedGraph S c).uncutEdges p).card ≤
      ((completeWeightedGraph S c).uncutEdges q).card by
    have hp2 := two_mul_card_uncutEdges_complete (S := S) c p
    have hq2 := two_mul_card_uncutEdges_complete (S := S) c q
    suffices hle : (∑ i : Fin k,
          (((p.colorClass S (le_of_eq hKv.symm) i).card *
            ((p.colorClass S (le_of_eq hKv.symm) i).card - 1) : ℕ) : ℤ)) ≤
        ∑ i : Fin k,
          (((q.colorClass S (le_of_eq hKv.symm) i).card *
            ((q.colorClass S (le_of_eq hKv.symm) i).card - 1) : ℕ) : ℤ) by
      have hnat : ∑ i : Fin k,
            (p.colorClass S (le_of_eq hKv.symm) i).card *
              ((p.colorClass S (le_of_eq hKv.symm) i).card - 1) ≤
          ∑ i : Fin k,
            (q.colorClass S (le_of_eq hKv.symm) i).card *
              ((q.colorClass S (le_of_eq hKv.symm) i).card - 1) := by
        exact_mod_cast hle
      omega
    let a : ℕ := S.card / k
    have hceil : (S.card + k - 1) / k ≤ a + 1 := by
      have hdiv : k * a + S.card % k = S.card := Nat.div_add_mod S.card k
      have hmod : S.card % k < k := Nat.mod_lt _ hk
      have hmul : (a + 2) * k = k * a + 2 * k := by ring
      have hlt : S.card + k - 1 < (a + 2) * k := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr hlt)
    have hcast_mul : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      intro n
      cases n with
      | zero => simp
      | succ m => push_cast; ring
    have hclass_eq : ∀ i : Fin k,
        p.colorClass S (le_of_eq hKv.symm) i =
          (p.restrictSub (le_of_eq hKv.symm)).colorClass S Finset.Subset.rfl i := by
      intro i; ext x; simp [KPartition.mem_colorClass_iff]
    have hp_eq : ∀ i : Fin k,
        (((p.colorClass S (le_of_eq hKv.symm) i).card *
            ((p.colorClass S (le_of_eq hKv.symm) i).card - 1) : ℕ) : ℤ) =
          (2 * (a : ℤ)) * ((p.colorClass S (le_of_eq hKv.symm) i).card : ℤ) -
            (a : ℤ) * ((a : ℤ) + 1) := by
      intro i
      rw [hcast_mul]
      have hpi := hp i
      rw [← hclass_eq i] at hpi
      have hlo : a ≤ (p.colorClass S (le_of_eq hKv.symm) i).card := hpi.1
      have hhi : (p.colorClass S (le_of_eq hKv.symm) i).card ≤ a + 1 := hpi.2.trans hceil
      have hzero : (((p.colorClass S (le_of_eq hKv.symm) i).card : ℤ) - a) *
          (((p.colorClass S (le_of_eq hKv.symm) i).card : ℤ) - (a + 1)) = 0 := by
        rcases (show (p.colorClass S (le_of_eq hKv.symm) i).card = a ∨
            (p.colorClass S (le_of_eq hKv.symm) i).card = a + 1 by omega) with h | h <;>
          simp [h]
      linarith
    have hq_ge : ∀ i : Fin k,
        (2 * (a : ℤ)) * ((q.colorClass S (le_of_eq hKv.symm) i).card : ℤ) -
            (a : ℤ) * ((a : ℤ) + 1) ≤
          (((q.colorClass S (le_of_eq hKv.symm) i).card *
            ((q.colorClass S (le_of_eq hKv.symm) i).card - 1) : ℕ) : ℤ) := by
      intro i
      rw [hcast_mul]
      exact nat_mul_pred_ge_linear _ a
    calc
      ∑ i : Fin k, (((p.colorClass S (le_of_eq hKv.symm) i).card *
            ((p.colorClass S (le_of_eq hKv.symm) i).card - 1) : ℕ) : ℤ)
        = ∑ i : Fin k, ((2 * (a : ℤ)) * ((p.colorClass S (le_of_eq hKv.symm) i).card : ℤ) -
            (a : ℤ) * ((a : ℤ) + 1)) :=
            Finset.sum_congr rfl fun i _ => hp_eq i
      _ = (2 * (a : ℤ)) * (∑ i : Fin k, ((p.colorClass S (le_of_eq hKv.symm) i).card : ℤ)) -
            (k : ℤ) * ((a : ℤ) * ((a : ℤ) + 1)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ = (2 * (a : ℤ)) * (∑ i : Fin k, ((q.colorClass S (le_of_eq hKv.symm) i).card : ℤ)) -
            (k : ℤ) * ((a : ℤ) * ((a : ℤ) + 1)) := by
            have hsp : (∑ i : Fin k, ((p.colorClass S (le_of_eq hKv.symm) i).card : ℤ)) =
                (S.card : ℤ) := by exact_mod_cast sum_colorClass_card (le_of_eq hKv.symm) p
            have hsq : (∑ i : Fin k, ((q.colorClass S (le_of_eq hKv.symm) i).card : ℤ)) =
                (S.card : ℤ) := by exact_mod_cast sum_colorClass_card (le_of_eq hKv.symm) q
            rw [hsp, hsq]
      _ = ∑ i : Fin k, ((2 * (a : ℤ)) * ((q.colorClass S (le_of_eq hKv.symm) i).card : ℤ) -
            (a : ℤ) * ((a : ℤ) + 1)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, (((q.colorClass S (le_of_eq hKv.symm) i).card *
            ((q.colorClass S (le_of_eq hKv.symm) i).card - 1) : ℕ) : ℤ) :=
            Finset.sum_le_sum fun i _ => hq_ge i)

private theorem exists_partition_of_sum_eq {A : Finset V} {d : Fin k → ℕ}
    (hsum : ∑ i : Fin k, d i = A.card) :
    ∃ f : A → Fin k, ∀ i : Fin k, (Finset.univ.filter (fun x : A => f x = i)).card = d i := by
  classical
  let e : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let prefixSum : ℕ → ℕ := fun m => ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.1 < m), d i
  have hprefix_zero : prefixSum 0 = 0 := by simp [prefixSum]
  have hprefix_succ : ∀ m (hm : m < k), prefixSum (m + 1) = prefixSum m + d ⟨m, hm⟩ := by
    intro m hm
    unfold prefixSum
    have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin k => j.1 < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert]
    · ring
    · simp
  have hprefix_mono : ∀ m₁ m₂, m₁ ≤ m₂ → prefixSum m₁ ≤ prefixSum m₂ := by
    intro m₁ m₂ h
    exact Finset.sum_le_sum_of_subset (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega)
  have hprefix_k : prefixSum k = A.card := by
    unfold prefixSum
    rw [show Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ by
      ext j; simp]
    exact hsum
  have hex : ∀ t : Fin A.card,
      ∃ i : Fin k, prefixSum i.1 ≤ t.1 ∧ t.1 < prefixSum (i.1 + 1) := by
    intro t
    have hne : (Finset.univ.filter (fun i : Fin k => t.1 < prefixSum (i.1 + 1))).Nonempty := by
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        have := hprefix_k
        rw [hprefix_zero] at this
        have := t.isLt
        omega
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show k - 1 + 1 = k by omega, hprefix_k]
      exact t.isLt
    let i := (Finset.univ.filter (fun j : Fin k => t.1 < prefixSum (j.1 + 1))).min' hne
    have hi_mem : t.1 < prefixSum (i.1 + 1) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hi_lo : prefixSum i.1 ≤ t.1 := by
      by_cases hi0 : i.1 = 0
      · rw [hi0, hprefix_zero]; exact Nat.zero_le _
      · by_contra hlt
        push Not at hlt
        let j : Fin k := ⟨i.1 - 1, by omega⟩
        have hj_mem : j ∈ Finset.univ.filter (fun r : Fin k => t.1 < prefixSum (r.1 + 1)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]
          rwa [show i.1 - 1 + 1 = i.1 by omega]
        have hle : i ≤ j := Finset.min'_le _ j hj_mem
        have : i.1 ≤ i.1 - 1 := hle
        omega
    exact ⟨i, hi_lo, hi_mem⟩
  let g : Fin A.card → Fin k := fun t => (hex t).choose
  have hg_spec : ∀ t : Fin A.card,
      prefixSum (g t).1 ≤ t.1 ∧ t.1 < prefixSum ((g t).1 + 1) := fun t => (hex t).choose_spec
  have hg_eq : ∀ (t : Fin A.card) (i : Fin k),
      g t = i ↔ prefixSum i.1 ≤ t.1 ∧ t.1 < prefixSum (i.1 + 1) := by
    intro t i
    constructor
    · rintro rfl; exact hg_spec t
    · intro ⟨hlo, hhi⟩
      have hs := hg_spec t
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hprefix_mono ((g t).1 + 1) i.1 hlt; omega
      · have := hprefix_mono (i.1 + 1) (g t).1 hgt; omega
  refine ⟨fun x => g (e x), fun i => ?_⟩
  have hbij : (Finset.univ.filter (fun x : A => g (e x) = i)).card =
      (Finset.univ.filter (fun t : Fin A.card => g t = i)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x _ y _ h; exact e.injective h
    · intro t ht
      refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [e.apply_symm_apply]
  rw [hbij]
  have hle_k : prefixSum (i.1 + 1) ≤ A.card := by
    rw [← hprefix_k]
    exact hprefix_mono _ _ i.isLt
  have hfilt_card :
      (Finset.univ.filter (fun t : Fin A.card => g t = i)).card =
        (Finset.Ico (prefixSum i.1) (prefixSum (i.1 + 1))).card := by
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [Finset.mem_Ico]
      exact (hg_eq t i).mp ht
    · intro t₁ _ t₂ _ h; exact Fin.ext h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨⟨n, lt_of_lt_of_le hn.2 hle_k⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hg_eq _ i).mpr hn
  rw [hfilt_card, Nat.card_Ico, hprefix_succ i.1 i.isLt, Fin.eta]
  omega

/-- If `A` and `B` are disjoint finite sets and `|B| ≤ ⌈|A ∪ B| / k⌉`, any `k`-partition of `B`
extends to a balanced `k`-partition of `A ∪ B` (key lemma for `theorem:max_cut_cliques`). -/
theorem exists_balanced_extension_of_card_le_ceil [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) (hk : 0 < k)
    (hB : B.card ≤ (A.card + B.card + k - 1) / k) (pB : KPartition B k) :
    ∃ p : KPartition (A ∪ B : Finset V) k,
      p.restrictSub Finset.subset_union_right = pB ∧ IsBalancedPartition p := by
  classical
  let N : ℕ := A.card + B.card
  let q : ℕ := N / k
  let r : ℕ := N % k
  have hN_card : (A ∪ B).card = N := Finset.card_union_of_disjoint hdisj
  let b : Fin k → ℕ := fun i => (pB.colorClass B Finset.Subset.rfl i).card
  have hb_sum : ∑ i : Fin k, b i = B.card := sum_colorClass_card Finset.Subset.rfl pB
  have hb_le_B : ∀ i : Fin k, b i ≤ B.card := fun i => by
    rw [← hb_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hr_lt : r < k := Nat.mod_lt N hk
  have hq_eq : k * q + r = N := Nat.div_add_mod N k
  have hceil : (N + k - 1) / k = if r = 0 then q else q + 1 := by
    split_ifs with hr0
    · have hNk : N = k * q := by omega
      have h1 : N + k - 1 = k * q + (k - 1) := by omega
      rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
    · have h1 : N + k - 1 = k * (q + 1) + (r - 1) := by
        have hmul : k * (q + 1) = k * q + k := by ring
        omega
      rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  have hB' : B.card ≤ (N + k - 1) / k := hB
  have htarget : ∃ t : Fin k → ℕ,
      (∀ i, b i ≤ t i) ∧
        (∀ i, q ≤ t i ∧ t i ≤ (N + k - 1) / k) ∧
        ∑ i : Fin k, t i = N := by
    by_cases hr0 : r = 0
    · refine ⟨fun _ => q, fun i => ?_, fun i => ?_, ?_⟩
      · have hBq : B.card ≤ q := by simpa [hceil, hr0] using hB'
        exact (hb_le_B i).trans hBq
      · simp [hceil, hr0]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
    · have hBq : B.card ≤ q + 1 := by simpa [hceil, hr0] using hB'
      have hr_pos : 1 ≤ r := by omega
      have hR : ∃ R : Finset (Fin k), R.card = r ∧ ∀ i : Fin k, b i = q + 1 → i ∈ R := by
        by_cases hex : ∃ i₀ : Fin k, b i₀ = q + 1
        · rcases hex with ⟨i₀, hi₀⟩
          have hsub_card : r - 1 ≤ (Finset.univ.erase i₀ : Finset (Fin k)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hsub_card
          refine ⟨insert i₀ R', ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hR'sub h)).1 rfl),
              hR'card]
            omega
          · intro i hi
            by_cases hii₀ : i = i₀
            · subst hii₀; exact Finset.mem_insert_self _ _
            · exfalso
              have hpair : b i + b i₀ ≤ B.card := by
                rw [← hb_sum]
                exact Finset.add_le_sum (s := Finset.univ) (f := b)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i₀) hii₀
              have htwo : 2 * (q + 1) ≤ B.card := by linarith
              linarith
        · push Not at hex
          have hsub_card : r ≤ (Finset.univ : Finset (Fin k)).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨R, _, hRcard⟩ := Finset.exists_subset_card_eq hsub_card
          exact ⟨R, hRcard, fun i hi => False.elim (hex i hi)⟩
      rcases hR with ⟨R, hRcard, hRmem⟩
      refine ⟨fun i => if i ∈ R then q + 1 else q, fun i => ?_, fun i => ?_, ?_⟩
      · dsimp only
        split_ifs with hi
        · exact (hb_le_B i).trans hBq
        · have hle := (hb_le_B i).trans hBq
          have hne : b i ≠ q + 1 := fun h => hi (hRmem i h)
          omega
      · dsimp only
        rw [hceil]
        simp only [hr0, ↓reduceIte]
        split_ifs <;> omega
      · have hsplit : ∑ i : Fin k, (if i ∈ R then q + 1 else q) =
            ∑ i : Fin k, q + ∑ i : Fin k, (if i ∈ R then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> omega
        rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hRcard]
        omega
  rcases htarget with ⟨t, hbt, ht_bounds, ht_sum⟩
  let d : Fin k → ℕ := fun i => t i - b i
  have hd_sum : ∑ i : Fin k, d i = A.card := by
    have hadd : ∑ i : Fin k, (d i + b i) = ∑ i : Fin k, t i :=
      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hbt i)
    rw [Finset.sum_add_distrib, hb_sum, ht_sum] at hadd
    omega
  obtain ⟨fA, hfA⟩ := exists_partition_of_sum_eq hd_sum
  let p : KPartition (A ∪ B : Finset V) k := fun x =>
    if hx : x.1 ∈ B then pB ⟨x.1, hx⟩
    else fA ⟨x.1, (Finset.mem_union.mp x.2).resolve_right hx⟩
  refine ⟨p, ?_, ?_⟩
  · funext x
    simp [p, x.2]
  · intro i
    have hclass : (p.colorClass (A ∪ B) Finset.Subset.rfl i).card = t i := by
      have hdisj_i : Disjoint (pB.colorClass B Finset.Subset.rfl i)
          ((Finset.univ.filter (fun x : A => fA x = i)).image Subtype.val) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [KPartition.mem_colorClass_iff] at hv1
        rw [Finset.mem_image] at hv2
        rcases hv2 with ⟨a, _, rfl⟩
        exact Finset.disjoint_left.mp hdisj a.2 hv1.1
      have hunion_i : p.colorClass (A ∪ B) Finset.Subset.rfl i =
          pB.colorClass B Finset.Subset.rfl i ∪
            (Finset.univ.filter (fun x : A => fA x = i)).image Subtype.val := by
        ext v
        simp only [KPartition.mem_colorClass_iff, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, hpv⟩
          by_cases hvB : v ∈ B
          · left
            refine ⟨hvB, ?_⟩
            simpa [p, hvB] using hpv
          · right
            have hvA : v ∈ A := hv.resolve_right hvB
            refine ⟨⟨v, hvA⟩, ?_, rfl⟩
            simpa [p, hvB] using hpv
        · rintro (⟨hvB, hpB⟩ | ⟨a, ha, rfl⟩)
          · refine ⟨Or.inr hvB, ?_⟩
            simpa [p, hvB] using hpB
          · have hvB : a.1 ∉ B := Finset.disjoint_left.mp hdisj a.2
            refine ⟨Or.inl a.2, ?_⟩
            simpa [p, hvB] using ha
      rw [hunion_i, Finset.card_union_of_disjoint hdisj_i,
        Finset.card_image_of_injective _ Subtype.val_injective, hfA i]
      exact Nat.add_sub_cancel' (hbt i)
    rw [hclass, hN_card]
    exact ht_bounds i

/-- The graph obtained from `G` by deleting a clique `V_C` and subtracting `c` from the weight of
every pair of distinct vertices in `N_G(V_C)` (inserting an edge of weight `-c` if not connected),
as in `theorem:max_cut_cliques`. -/
noncomputable def cliqueReducedGraph [DecidableEq V] (G : WeightedGraph V) (VC : Finset V)
    (c : ℝ) : WeightedGraph V := by
  classical
  let N := G.neighborhood VC
  let V' := G.verts \ VC
  exact
    { verts := V'
      graph :=
        { Adj := fun u v =>
            u ∈ V' ∧ v ∈ V' ∧ u ≠ v ∧ (G.graph.Adj u v ∨ (u ∈ N ∧ v ∈ N))
          symm := ⟨fun _ _ ⟨hu, hv, hne, h⟩ =>
            ⟨hv, hu, hne.symm, h.elim (fun h1 => Or.inl h1.symm) (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩)⟩⟩
          loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩ }
      adj_mem_verts := fun _ _ ⟨hu, hv, _, _⟩ => ⟨hu, hv⟩
      weight := fun e =>
        if (∀ x ∈ e, x ∈ V') ∧ ¬ e.IsDiag then
          (if ∀ x ∈ e, x ∈ N then G.weight e - c else G.weight e)
        else 0
      weight_eq_zero_of_not_mem := fun e he => by
        split_ifs with h1 h2
        · exfalso
          apply he
          induction e using Sym2.ind with
          | _ u v =>
            exact ⟨h1.1 u (Sym2.mem_mk_left u v), h1.1 v (Sym2.mem_mk_right u v),
              by simpa [Sym2.mk_isDiag_iff] using h1.2,
              Or.inr ⟨h2 u (Sym2.mem_mk_left u v), h2 v (Sym2.mem_mk_right u v)⟩⟩
        · apply G.weight_eq_zero_of_not_mem
          intro hG
          apply he
          induction e using Sym2.ind with
          | _ u v =>
            exact ⟨h1.1 u (Sym2.mem_mk_left u v), h1.1 v (Sym2.mem_mk_right u v),
              by simpa [Sym2.mk_isDiag_iff] using h1.2, Or.inl hG⟩
        · rfl }

theorem cliqueReducedGraph_verts [DecidableEq V] (G : WeightedGraph V) (VC : Finset V) (c : ℝ) :
    (cliqueReducedGraph G VC c).verts = G.verts \ VC := by
  classical
  rfl

/-- Data transformation for the Same Neighbourhood Clique rule (`theorem:max_cut_cliques`). -/
noncomputable def cliqueReduction [DecidableEq V] (G : WeightedGraph V) (VC : Finset V) (c : ℝ)
    (hk : 0 < k)
    (hcard : (G.neighborhood VC).card ≤ (VC.card + (G.neighborhood VC).card + k - 1) / k) :
    DataTransformation V k G where
  target := cliqueReducedGraph G VC c
  reconstruct := by
    classical
    intro p'
    let N := G.neighborhood VC
    have hdisj : Disjoint VC N := G.disjoint_neighborhood VC
    have hNsub : N ⊆ (cliqueReducedGraph G VC c).verts := by
      rw [cliqueReducedGraph_verts]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨G.neighborhood_subset_verts VC hx,
        Finset.disjoint_right.mp hdisj hx⟩
    have hex := exists_balanced_extension_of_card_le_ceil hdisj hk hcard (p'.restrictSub hNsub)
    let pCN := hex.choose
    exact fun x =>
      if hx : x.1 ∈ VC then pCN ⟨x.1, Finset.mem_union_left N hx⟩
      else p' ⟨x.1, (cliqueReducedGraph_verts G VC c).symm ▸ Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩

theorem cliqueReduction_target [DecidableEq V] (G : WeightedGraph V) (VC : Finset V) (c : ℝ)
    (hk : 0 < k)
    (hcard : (G.neighborhood VC).card ≤ (VC.card + (G.neighborhood VC).card + k - 1) / k) :
    (cliqueReduction (k := k) G VC c hk hcard).target = cliqueReducedGraph G VC c := by
  rfl

theorem cliqueReduction_isReduction [DecidableEq V] (G : WeightedGraph V) {VC : Finset V}
    (hVCsub : VC ⊆ G.verts) (hVCne : VC.Nonempty) (c : ℝ) (hk : 0 < k)
    (hcard : (G.neighborhood VC).card ≤ (VC.card + (G.neighborhood VC).card + k - 1) / k) :
    (cliqueReduction (k := k) G VC c hk hcard).IsReduction := by
  rw [DataTransformation.isReduction_iff]
  left
  change (cliqueReducedGraph G VC c).verts.card < G.verts.card
  rw [cliqueReducedGraph_verts, Finset.card_sdiff_of_subset hVCsub]
  have hpos : 0 < VC.card := Finset.card_pos.mpr hVCne
  have hle : VC.card ≤ G.verts.card := Finset.card_le_card hVCsub
  omega

/-- **Theorem (`theorem:max_cut_cliques`, Same Neighbourhood Clique)**: Given a clique `V_C ⊆ V`
where every edge incident to any vertex of `V_C` has constant positive weight `c > 0`, every
vertex in `V_C` has the same external neighborhood `N(V_C)`, and
`|N(V_C)| ≤ ⌈|V_C ∪ N(V_C)| / k⌉`, deleting `V_C` and subtracting `c` from all pairs in `N(V_C)`
is an optimality-preserving data reduction rule for Maximum `k`-Cut. -/
theorem same_neighbourhood_clique_isOptimalityPreserving [DecidableEq V] (G : WeightedGraph V)
    {VC : Finset V} (hVCsub : VC ⊆ G.verts) (hclique : G.graph.IsClique (VC : Set V)) {c : ℝ}
    (hc : 0 < c) (hweight : ∀ v ∈ VC, ∀ e ∈ G.incidentEdges v, G.weight e = c)
    (hsameN : ∀ v ∈ VC, G.neighborFinset v \ VC = G.neighborhood VC) (hk : 0 < k)
    (hcard : (G.neighborhood VC).card ≤ (VC.card + (G.neighborhood VC).card + k - 1) / k) :
    (cliqueReduction (k := k) G VC c hk hcard).IsOptimalityPreserving := by
  classical
  rw [DataTransformation.isOptimalityPreserving_iff]
  intro p' hp'
  let N := G.neighborhood VC
  let G' := cliqueReducedGraph G VC c
  let K := completeWeightedGraph (VC ∪ N) c
  have hdisj : Disjoint VC N := G.disjoint_neighborhood VC
  have hG'v : G'.verts = G.verts \ VC := cliqueReducedGraph_verts G VC c
  have hNsubG' : N ⊆ G'.verts := by
    rw [hG'v]
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨G.neighborhood_subset_verts VC hx, Finset.disjoint_right.mp hdisj hx⟩
  have hverts_sum : (G' + K).verts = G.verts := by
    ext x
    rw [WeightedGraph.mem_verts_add, hG'v, completeWeightedGraph_verts, Finset.mem_sdiff,
      Finset.mem_union]
    constructor
    · rintro (⟨hx, _⟩ | hx | hx)
      · exact hx
      · exact hVCsub hx
      · exact G.neighborhood_subset_verts VC hx
    · intro hx
      by_cases hxVC : x ∈ VC
      · exact Or.inr (Or.inl hxVC)
      · exact Or.inl ⟨hx, hxVC⟩
  have hweq : WeightedGraph.WeightEquiv (G' + K) G := by
    rw [WeightedGraph.weightEquiv_iff]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [WeightedGraph.weight_add]
      by_cases huv : u = v
      · subst huv
        have h1 : G'.weight s(u, u) = 0 := G'.weight_eq_zero_of_not_mem _ (by simp)
        have h2 : K.weight s(u, u) = 0 := K.weight_eq_zero_of_not_mem _ (by simp)
        have h3 : G.weight s(u, u) = 0 := G.weight_eq_zero_of_not_mem _ (by simp)
        rw [h1, h2, h3, add_zero]
      · have hnd : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
        by_cases huVC : u ∈ VC <;> by_cases hvVC : v ∈ VC
        · have h1 : G'.weight s(u, v) = 0 := by
            apply G'.weight_eq_zero_of_not_mem
            intro hmem
            exact (Finset.mem_sdiff.mp (hG'v ▸ (G'.adj_mem_verts hmem).1)).2 huVC
          have h2 : K.weight s(u, v) = c :=
            completeWeightedGraph_weight_of_mem (Finset.mem_union_left N huVC)
              (Finset.mem_union_left N hvVC) huv
          have hadj : G.graph.Adj u v := hclique huVC hvVC huv
          have h3 : G.weight s(u, v) = c :=
            hweight u huVC s(u, v)
              (WeightedGraph.mem_incidentEdges.mpr ⟨hadj, Sym2.mem_mk_left u v⟩)
          rw [h1, h2, h3, zero_add]
        · have h1 : G'.weight s(u, v) = 0 := by
            apply G'.weight_eq_zero_of_not_mem
            intro hmem
            exact (Finset.mem_sdiff.mp (hG'v ▸ (G'.adj_mem_verts hmem).1)).2 huVC
          by_cases hvN : v ∈ N
          · have h2 : K.weight s(u, v) = c :=
              completeWeightedGraph_weight_of_mem (Finset.mem_union_left N huVC)
                (Finset.mem_union_right VC hvN) huv
            have hv_nbr : v ∈ G.neighborFinset u \ VC := by rwa [hsameN u huVC]
            have hadj : G.graph.Adj u v :=
              WeightedGraph.mem_neighborFinset.mp (Finset.mem_sdiff.mp hv_nbr).1
            have h3 : G.weight s(u, v) = c :=
              hweight u huVC s(u, v)
                (WeightedGraph.mem_incidentEdges.mpr ⟨hadj, Sym2.mem_mk_left u v⟩)
            rw [h1, h2, h3, zero_add]
          · have h2 : K.weight s(u, v) = 0 := by
              apply K.weight_eq_zero_of_not_mem
              intro hmem
              have hmemV : v ∈ VC ∪ N := (K.adj_mem_verts hmem).2
              rcases Finset.mem_union.mp hmemV with h | h
              · exact hvVC h
              · exact hvN h
            have h3 : G.weight s(u, v) = 0 := by
              apply G.weight_eq_zero_of_not_mem
              intro hadj
              exact hvN (WeightedGraph.mem_neighborhood_iff.mpr ⟨hvVC, u, huVC, hadj⟩)
            rw [h1, h2, h3, add_zero]
        · have h1 : G'.weight s(u, v) = 0 := by
            apply G'.weight_eq_zero_of_not_mem
            intro hmem
            exact (Finset.mem_sdiff.mp (hG'v ▸ (G'.adj_mem_verts hmem).2)).2 hvVC
          by_cases huN : u ∈ N
          · have h2 : K.weight s(u, v) = c :=
              completeWeightedGraph_weight_of_mem (Finset.mem_union_right VC huN)
                (Finset.mem_union_left N hvVC) huv
            have hu_nbr : u ∈ G.neighborFinset v \ VC := by rwa [hsameN v hvVC]
            have hadj : G.graph.Adj u v :=
              (WeightedGraph.mem_neighborFinset.mp (Finset.mem_sdiff.mp hu_nbr).1).symm
            have h3 : G.weight s(u, v) = c :=
              hweight v hvVC s(u, v)
                (WeightedGraph.mem_incidentEdges.mpr ⟨hadj, Sym2.mem_mk_right u v⟩)
            rw [h1, h2, h3, zero_add]
          · have h2 : K.weight s(u, v) = 0 := by
              apply K.weight_eq_zero_of_not_mem
              intro hmem
              have hmemU : u ∈ VC ∪ N := (K.adj_mem_verts hmem).1
              rcases Finset.mem_union.mp hmemU with h | h
              · exact huVC h
              · exact huN h
            have h3 : G.weight s(u, v) = 0 := by
              apply G.weight_eq_zero_of_not_mem
              intro hadj
              exact huN (WeightedGraph.mem_neighborhood_iff.mpr ⟨huVC, v, hvVC, hadj.symm⟩)
            rw [h1, h2, h3, add_zero]
        · by_cases hbothN : u ∈ N ∧ v ∈ N
          · have huV : u ∈ G.verts := G.neighborhood_subset_verts VC hbothN.1
            have hvV : v ∈ G.verts := G.neighborhood_subset_verts VC hbothN.2
            have h1 : G'.weight s(u, v) = G.weight s(u, v) - c := by
              change (if (∀ x ∈ s(u, v), x ∈ G.verts \ VC) ∧ ¬ (s(u, v) : Sym2 V).IsDiag then
                (if ∀ x ∈ s(u, v), x ∈ N then G.weight s(u, v) - c else G.weight s(u, v))
                else 0) = _
              simp [huV, hvV, huVC, hvVC, huv, hbothN.1, hbothN.2]
            have h2 : K.weight s(u, v) = c :=
              completeWeightedGraph_weight_of_mem (Finset.mem_union_right VC hbothN.1)
                (Finset.mem_union_right VC hbothN.2) huv
            rw [h1, h2]
            ring
          · have h2 : K.weight s(u, v) = 0 := by
              apply K.weight_eq_zero_of_not_mem
              intro hmem
              have hm := K.adj_mem_verts hmem
              have huN : u ∈ N := (Finset.mem_union.mp hm.1).resolve_left huVC
              have hvN : v ∈ N := (Finset.mem_union.mp hm.2).resolve_left hvVC
              exact hbothN ⟨huN, hvN⟩
            rw [h2, add_zero]
            by_cases hvertsUV : u ∈ G.verts ∧ v ∈ G.verts
            · change (if (∀ x ∈ s(u, v), x ∈ G.verts \ VC) ∧ ¬ (s(u, v) : Sym2 V).IsDiag then
                (if ∀ x ∈ s(u, v), x ∈ N then G.weight s(u, v) - c else G.weight s(u, v))
                else 0) = G.weight s(u, v)
              simp [hvertsUV.1, hvertsUV.2, huVC, hvVC, huv, hbothN]
            · have h1 : G'.weight s(u, v) = 0 := by
                apply G'.weight_eq_zero_of_not_mem
                intro hmem
                have hm := G'.adj_mem_verts hmem
                exact hvertsUV
                  ⟨(Finset.mem_sdiff.mp (le_of_eq hG'v hm.1)).1,
                    (Finset.mem_sdiff.mp (le_of_eq hG'v hm.2)).1⟩
              have h3 : G.weight s(u, v) = 0 := by
                apply G.weight_eq_zero_of_not_mem
                intro hmem
                exact hvertsUV (G.adj_mem_verts hmem)
              rw [h1, h3]
  let p := (cliqueReduction (k := k) G VC c hk hcard).reconstruct p'
  let pSum : KPartition (G' + K).verts k := p.restrictSub (le_of_eq hverts_sum)
  have hex := exists_balanced_extension_of_card_le_ceil hdisj hk hcard (p'.restrictSub hNsubG')
  have hp_G' : pSum.restrictSub (WeightedGraph.verts_subset_add_left G' K) = p' := by
    funext x
    have hx : x.1 ∉ VC := (Finset.mem_sdiff.mp (le_of_eq hG'v x.2)).2
    simp [pSum, p, cliqueReduction, hx]
  have hp_K :
      (pSum.restrictSub (WeightedGraph.verts_subset_add_right G' K)).restrictSub
        (le_of_eq (completeWeightedGraph_verts (VC ∪ N) c).symm) = hex.choose := by
    funext x
    by_cases hxVC : x.1 ∈ VC
    · simp [pSum, p, cliqueReduction, hxVC]
    · have hxN : x.1 ∈ N := (Finset.mem_union.mp x.2).resolve_left hxVC
      have hspec := congrFun hex.choose_spec.1 ⟨x.1, hxN⟩
      simp only [KPartition.restrictSub_apply] at hspec
      simp only [pSum, p, cliqueReduction, KPartition.restrictSub_apply, hxVC, ↓reduceDIte]
      exact hspec.symm
  have hoptSum : (G' + K).IsOptimalKCut pSum := by
    apply graph_sum_optimality pSum
    · rw [hp_G']; exact hp'
    · apply completeWeightedGraph_isOptimalKCut_of_balanced hc hk
      rw [hp_K]
      exact hex.choose_spec.2
  rw [WeightedGraph.isOptimalKCut_iff]
  intro q
  let qSum : KPartition (G' + K).verts k := q.restrictSub (le_of_eq hverts_sum)
  have hq_eq : G.cutWeight q = (G' + K).cutWeight qSum := by
    have h := WeightedGraph.cutWeight_eq_of_weightEquiv hverts_sum hweq qSum
    have hq_id : qSum.restrictSub (le_of_eq hverts_sum.symm) = q := by funext x; rfl
    rw [hq_id] at h
    exact h.symm
  have hp_eq : G.cutWeight p = (G' + K).cutWeight pSum := by
    have h := WeightedGraph.cutWeight_eq_of_weightEquiv hverts_sum hweq pSum
    have hp_id : pSum.restrictSub (le_of_eq hverts_sum.symm) = p := by funext x; rfl
    rw [hp_id] at h
    exact h.symm
  rw [hq_eq, hp_eq]
  exact (WeightedGraph.isOptimalKCut_iff _ _).mp hoptSum qSum

end CliqueReduction

end Papers.arxiv_2607_03281
