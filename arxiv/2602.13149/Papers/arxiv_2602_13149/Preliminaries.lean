module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Pax Mallee, "Propagation
   processes on (hyper)graphs: where zero forcing and burning meet", arXiv:2602.13149 (v1),
   https://arxiv.org/abs/2602.13149v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcingComponents
public import PaperLib.Combinatorics.Hypergraph.Burning
public import PaperLib.Combinatorics.SimpleGraph.BurningSequence

import PaperLib.Combinatorics.Hypergraph.ListColoring

/-!
# Preliminaries for Propagation Processes on (Hyper)graphs (`arXiv:2602.13149`, Section 2)

Formalizes the preliminary theorems, definitions, reductions, examples, and erratum repair from
Section 2 of Aida Abiad and Pax Mallee,
*Propagation processes on (hyper)graphs: where zero forcing and burning meet*
(`main.tex`, `arXiv:2602.13149v1`):

1. **Zero forcing component additivity**:
   indexed connected-component additivity `zeroForcingNumber_eq_sum_fin_components` derived from
   `SimpleGraph.zeroForcingNumber_eq_sum_connectedComponent`.
2. **Uncolored-neighbor lemma and statement discrepancy**:
   counterexample `erratum_zfp_neighbor_uncolored_counterexample` showing that `∀ v ∈ V(G)` fails on
   `completeGraph (Fin 2)` (whereas `∀ v ∈ B` holds), minimum-order bound
   `two_le_card_of_one_le_minDegree`, and repaired statement `zfp_neighbor_uncolored_repaired` via
   `SimpleGraph.exists_adj_notMem_of_minDegree_pos`.
3. **Redundant fire sources, Figure 3, and Bonato's distance characterization (`Example 2.3`)**:
   `IsRedundantSource` and its coverage characterization `isRedundantSource_last_iff_init_covers`,
   `figThreeGraph`, exact burning number `burningNumber_figThreeGraph`, redundant and non-redundant
   optimal burning sequences `isRoundBurningSeq_figThreeGraph_redundant` and
   `isRoundBurningSeq_figThreeGraph_nonredundant`, and Bonato's characterization
   `alternative_burning_characterization` / `connected_alternative_burning_characterization`.
4. **Hypergraph burning reduction (`2`-uniform hypergraphs), lazy burning example (`Example
2.5`), and lazy vs.
   round-by-round inequality**:
   round-by-round `2`-uniform reduction `isUniform_two_nonSingletonBurnStep_eq` and
   `isUniform_two_burningNumber_eq_primalGraph_induce`, `figOneHypergraph` with exact lazy burning
   rounds and `lazyBurningNumber_figOneHypergraph` (`b_L = 1`), `2`-uniform component evaluation
   `isUniform_two_lazyBurningNumber_eq_sum_fin_components`, and
   `hypergraph_lazyBurningNumber_le_burningNumber` (`b_L(H) ≤ b(H)`).

## Main declarations

- `zeroForcingNumber_eq_sum_fin_components`
- `erratum_zfp_neighbor_uncolored_counterexample`, `two_le_card_of_one_le_minDegree`,
  `zfp_neighbor_uncolored_repaired`
- `IsRedundantSource`, `isRedundantSource_iff_exists_edist_le`, `iso_isRedundantSource_iff`,
  `isRedundantSource_last_iff_init_covers`, `isRedundantSource_last_iff_biUnion_init_eq_univ`,
  `one_le_of_isRedundantSource_last`
- `figThreeGraph`, `burningNumber_figThreeGraph`, `isRoundBurningSeq_figThreeGraph_redundant`,
  `isRoundBurningSeq_figThreeGraph_nonredundant`, `alternative_burning_characterization`,
  `connected_alternative_burning_characterization`
- `isUniform_two_nonSingletonBurnStep_eq`, `isUniform_two_burningNumber_eq_primalGraph_induce`,
  `figOneHypergraph`, `lazyBurnStep_figOneHypergraph_round_one`,
  `lazyBurnStep_figOneHypergraph_round_two`, `lazyBurnStep_figOneHypergraph_round_three`,
  `lazyBurningNumber_figOneHypergraph`, `isUniform_two_lazyBurningNumber_eq_componentCount`,
  `isUniform_two_lazyBurningNumber_eq_sum_fin_components`,
  `hypergraph_lazyBurningNumber_le_burningNumber`

## Source correspondence

`main.tex` (`arXiv:2602.13149v1`), Section 2
(`\label{sec:preliminaries}`, lines 97–812).

## Formalization Notes

- `\label{lemma:zfp-neighbor-uncolored}` (lines 274–277): states `∀ v ∈ V(G)` instead of
  `∀ v ∈ B`; refuted on `completeGraph (Fin 2)` with `B = {0}` and `v = 1` in
  `erratum_zfp_neighbor_uncolored_counterexample`, and repaired on `v ∈ B` in
  `zfp_neighbor_uncolored_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2602_13149

/-! ### 1. Zero Forcing Preliminaries and Erratum Repair -/

section ZeroForcingPrelims

open SimpleGraph

/-- Component additivity of the zero forcing number indexed by a finite enumeration of the
connected components of `G`. -/
theorem zeroForcingNumber_eq_sum_fin_components {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (c : Fin k ≃ G.ConnectedComponent) :
    G.zeroForcingNumber = ∑ i : Fin k, (G.induce (c i).supp).zeroForcingNumber := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [G.zeroForcingNumber_eq_sum_connectedComponent, ← Equiv.sum_comp c]

/-- Counterexample showing that the uncolored-neighbor property does not hold for arbitrary
vertices `v ∈ V(G)`: on `K₂ = completeGraph (Fin 2)` (`n = 2 ≥ 2` and `δ = 1 ≥ 1`), `B = {0}` is
a minimum zero forcing set (`|B| = 1 = Z(K₂)`), yet vertex `v = 1 ∉ B` has only `0 ∈ B` as a
neighbor, so it has no neighbor outside `B`. -/
theorem erratum_zfp_neighbor_uncolored_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (B : Set (Fin 2)),
      2 ≤ Fintype.card (Fin 2) ∧ 1 ≤ G.minDegree ∧
      G.IsZeroForcingSet B ∧ B.ncard = G.zeroForcingNumber ∧
      ∃ v : Fin 2, ¬ ∃ w : Fin 2, w ∉ B ∧ G.Adj v w := by
  refine ⟨completeGraph (Fin 2), inferInstance, ({0} : Set (Fin 2)), by decide, ?_, ?_, ?_, 1,
    ?_⟩
  · obtain ⟨v, hv⟩ := (completeGraph (Fin 2)).exists_minimal_degree_vertex
    rw [hv]
    change 0 < (completeGraph (Fin 2)).degree v
    rw [(completeGraph (Fin 2)).degree_pos_iff_exists_adj]
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · have hstep : (1 : Fin 2) ∈ (completeGraph (Fin 2)).zeroForcingStep ({0} : Set (Fin 2)) := by
      refine ((completeGraph (Fin 2)).mem_zeroForcingStep _ _).mpr
        (Or.inr ⟨0, by simp, by simp, by decide, fun w hw hw0 ↦ ?_⟩)
      fin_cases w <;> simp_all
    refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    fin_cases v
    · exact (completeGraph (Fin 2)).subset_zeroForcingClosure _ (Set.mem_singleton 0)
    · exact (completeGraph (Fin 2)).zeroForcingStep_subset_zeroForcingClosure _ hstep
  · rw [Set.ncard_singleton, completeGraph_eq_top, zeroForcingNumber_top, Nat.card_fin]
  · rintro ⟨w, hw, hadj⟩
    fin_cases w
    · exact hw (Set.mem_singleton 0)
    · exact absurd hadj (by decide)

/-- Every finite graph with `1 ≤ G.minDegree` automatically has at least two vertices
(`2 ≤ Fintype.card V`), so the order lower bound follows from positive minimum degree. -/
theorem two_le_card_of_one_le_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) : 2 ≤ Fintype.card V := by
  by_contra! hlt
  have hle1 : Fintype.card V ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    simp [minDegree] at hδ
  · have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hdeg1 : 1 ≤ G.degree v₀ := hδ.trans (G.minDegree_le_degree v₀)
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v₀).mp hdeg1
    exact G.ne_of_adj hw (Subsingleton.elim v₀ w)

/-- Uncolored-neighbor theorem (Amos--Caro--Davila--Pepper 2015) restricted to `v ∈ B`: for any
finite graph `G` with `1 ≤ G.minDegree` (hence `2 ≤ Fintype.card V` by
`two_le_card_of_one_le_minDegree`), every vertex `v` in a minimum zero forcing set `B` has a
neighbor `w ∉ B`. -/
theorem zfp_neighbor_uncolored_repaired {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) {B : Set V}
    (hB : G.IsZeroForcingSet B) (hcard : B.ncard = G.zeroForcingNumber) {v : V} (hv : v ∈ B) :
    ∃ w : V, w ∉ B ∧ G.Adj v w :=
  G.exists_adj_notMem_of_minDegree_pos hδ hB hcard hv

end ZeroForcingPrelims

/-! ### 2. Redundant Fire Sources -/

section RedundantSource

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- A fire source `x t` at round `t : Fin k` is *redundant* in `G` if `x t` is adjacent to some
vertex already burned before round `t + 1` (so it would have caught fire at round `t + 1` even
without being chosen as a source). -/
def IsRedundantSource (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) (t : Fin k) : Prop :=
  ∃ u ∈ G.burnRoundSet x t.val, G.Adj u (x t)

/-- Definitional expansion of `IsRedundantSource`. -/
lemma isRedundantSource_def (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) (t : Fin k) :
    IsRedundantSource G x t = (∃ u ∈ G.burnRoundSet x t.val, G.Adj u (x t)) := rfl

/-- Membership characterization of `IsRedundantSource`. -/
@[simp, grind =] theorem isRedundantSource_iff {G : SimpleGraph V} {k : ℕ} {x : Fin k → V}
    {t : Fin k} :
    IsRedundantSource G x t ↔ ∃ u ∈ G.burnRoundSet x t.val, G.Adj u (x t) := Iff.rfl

/-- The initial source (`t = 0`) of any sequence is never redundant, because no vertex is burned
before round `1`. -/
theorem not_isRedundantSource_zero (G : SimpleGraph V) {k : ℕ} (x : Fin (k + 1) → V) :
    ¬ IsRedundantSource G x 0 := by
  simp

/-- Distance characterization of `IsRedundantSource`: assuming `x t ∉ G.burnRoundSet x t.val`,
source `x t` is redundant if and only if `G.edist (x j) (x t) ≤ t.val - j.val` for some `j < t`.
-/
theorem isRedundantSource_iff_exists_edist_le {G : SimpleGraph V} {k : ℕ} {x : Fin k → V}
    {t : Fin k} (hnot : x t ∉ G.burnRoundSet x t.val) :
    IsRedundantSource G x t ↔
      ∃ j : Fin k, j.val < t.val ∧ G.edist (x j) (x t) ≤ (t.val - j.val : ℕ) := by
  constructor
  · rintro ⟨u, hu, hadj⟩
    obtain ⟨j, hjt, hj⟩ := (mem_burnRoundSet_iff t.isLt.le).mp hu
    refine ⟨j, hjt, ?_⟩
    calc
      G.edist (x j) (x t) ≤ G.edist (x j) u + G.edist u (x t) := G.edist_triangle
      _ ≤ ((t.val - 1 - j.val : ℕ) : ℕ∞) + 1 := add_le_add hj (edist_eq_one_iff_adj.mpr hadj).le
      _ = ((t.val - j.val : ℕ) : ℕ∞) := by
        have hnat : (t.val - 1 - j.val) + 1 = t.val - j.val := by omega
        rw [← hnat]; push_cast; rfl
  · rintro ⟨j, hjt, hj⟩
    have hrad : t.val - j.val = (t.val - 1 - j.val) + 1 := by omega
    rw [hrad] at hj
    have hmem : x t ∈ G.burnStep (G.closedBallFinset (x j) (t.val - 1 - j.val)) := by
      rw [burnStep_closedBallFinset, mem_closedBallFinset]
      exact hj
    rcases mem_burnStep.mp hmem with hball | ⟨u, hu, hadj⟩
    · exact absurd ((mem_burnRoundSet_iff t.isLt.le).mpr
        ⟨j, hjt, mem_closedBallFinset.mp hball⟩) hnot
    · exact ⟨u, (mem_burnRoundSet_iff t.isLt.le).mpr ⟨j, hjt, mem_closedBallFinset.mp hu⟩, hadj⟩

/-- Graph isomorphisms preserve and reflect redundant fire sources. -/
theorem iso_isRedundantSource_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {x : Fin k → V} {t : Fin k} :
    IsRedundantSource H (e ∘ x) t ↔ IsRedundantSource G x t := by
  simp only [isRedundantSource_iff, ← e.burnRoundSet_map, Finset.mem_map,
    Equiv.coe_toEmbedding, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hadj⟩
    exact ⟨u, hu, e.map_rel_iff.mp hadj⟩
  · rintro ⟨u, hu, hadj⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e.map_rel_iff.mpr hadj⟩

/-- In a round-by-round burning sequence of length `b + 1`, the last source `x (Fin.last b)` is
redundant if and only if the first `b` sources alone already burn the entire graph by round `b + 1`,
i.e., every vertex `y : V` satisfies `G.edist (x j.castSucc) y ≤ b - j.val` for some `j : Fin b`. -/
theorem isRedundantSource_last_iff_init_covers {G : SimpleGraph V} {b : ℕ} {x : Fin (b + 1) → V}
    (hx : G.IsRoundBurningSeq (b + 1) x) :
    IsRedundantSource G x (Fin.last b) ↔
      ∀ y : V, ∃ j : Fin b, G.edist (x j.castSucc) y ≤ (b - j.val : ℕ) := by
  constructor
  · intro hred y
    obtain ⟨k, hk⟩ := isBurningSeq_succ_iff.mp hx.isBurningSeq y
    refine Fin.lastCases ?_ (fun j hj ↦ ⟨j, hj⟩) k hk
    intro hlast
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, nonpos_iff_eq_zero,
      edist_eq_zero_iff] at hlast
    subst hlast
    obtain ⟨j, hjb, hj⟩ := (isRedundantSource_iff_exists_edist_le (hx.1 (Fin.last b))).mp hred
    exact ⟨⟨j.val, hjb⟩, by simpa using hj⟩
  · intro hcov
    obtain ⟨j, hj⟩ := hcov (x (Fin.last b))
    rw [isRedundantSource_iff_exists_edist_le (hx.1 (Fin.last b))]
    exact ⟨j.castSucc, j.isLt, by simpa using hj⟩

/-- `Finset.biUnion` form of `isRedundantSource_last_iff_init_covers`: in a round-by-round burning
sequence of length `b + 1`, the last source is redundant if and only if the closed balls of radii
`b - j.val` around the first `b` sources cover `Finset.univ`. -/
theorem isRedundantSource_last_iff_biUnion_init_eq_univ [DecidableEq V] {G : SimpleGraph V}
    {b : ℕ} {x : Fin (b + 1) → V} (hx : G.IsRoundBurningSeq (b + 1) x) :
    IsRedundantSource G x (Fin.last b) ↔
      (Finset.univ.biUnion fun j : Fin b ↦ G.closedBallFinset (x j.castSucc) (b - j.val)) =
        Finset.univ := by
  rw [isRedundantSource_last_iff_init_covers hx, Finset.ext_iff]
  simp

/-- If a round-by-round burning sequence of length `b + 1` has a redundant last source, then
`1 ≤ b` (equivalently, the sequence has length at least `2`). -/
theorem one_le_of_isRedundantSource_last {G : SimpleGraph V} {b : ℕ} {x : Fin (b + 1) → V}
    (hred : IsRedundantSource G x (Fin.last b)) : 1 ≤ b := by
  cases b with
  | zero => exact absurd hred (not_isRedundantSource_zero G x)
  | succ b' => exact Nat.succ_le_succ (Nat.zero_le b')

end RedundantSource

/-! ### 3. Eight-Vertex Burning Witness and Bonato's Characterization -/

section FigThreeBurning

open SimpleGraph

/-- Decidable boolean adjacency predicate for `figThreeGraph`. -/
def figThreeAdjBool (u v : Fin 8) : Bool :=
  let p : ℕ × ℕ := if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val)
  p == (0, 1) || p == (1, 2) || p == (1, 3) || p == (1, 5) ||
    p == (3, 4) || p == (5, 6) || p == (5, 7) || p == (6, 7)

private lemma figThreeAdjBool_symm (u v : Fin 8) :
    figThreeAdjBool u v = figThreeAdjBool v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma figThreeAdjBool_irrefl (u : Fin 8) : figThreeAdjBool u u = false := by
  fin_cases u <;> rfl

/-- An 8-vertex graph on `Fin 8` (`v_k ↦ k - 1`) with edges
`{0,1}, {1,2}, {1,3}, {1,5}, {3,4}, {5,6}, {5,7}, {6,7}`. -/
def figThreeGraph : SimpleGraph (Fin 8) where
  Adj u v := figThreeAdjBool u v = true
  symm := ⟨fun u v h ↦ by rwa [figThreeAdjBool_symm]⟩
  loopless := ⟨fun u h ↦ by
    have hirr : figThreeAdjBool u u = false := figThreeAdjBool_irrefl u
    rw [hirr] at h
    cases h⟩

/-- Decidable adjacency instance for `figThreeGraph`. -/
instance instDecidableRelFigThreeGraphAdj : DecidableRel figThreeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (figThreeAdjBool u v = true))

private lemma figThreeGraph_adj_iff (u v : Fin 8) :
    figThreeGraph.Adj u v ↔ figThreeAdjBool u v = true := Iff.rfl

private lemma adj_figThreeGraph_0_1 : figThreeGraph.Adj 0 1 := by
  rw [figThreeGraph_adj_iff]; rfl
private lemma adj_figThreeGraph_1_2 : figThreeGraph.Adj 1 2 := by
  rw [figThreeGraph_adj_iff]; rfl
private lemma adj_figThreeGraph_1_3 : figThreeGraph.Adj 1 3 := by
  rw [figThreeGraph_adj_iff]; rfl
private lemma adj_figThreeGraph_1_5 : figThreeGraph.Adj 1 5 := by
  rw [figThreeGraph_adj_iff]; rfl
private lemma adj_figThreeGraph_3_4 : figThreeGraph.Adj 3 4 := by
  rw [figThreeGraph_adj_iff]; rfl
private lemma adj_figThreeGraph_5_6 : figThreeGraph.Adj 5 6 := by
  rw [figThreeGraph_adj_iff]; rfl
private lemma adj_figThreeGraph_5_7 : figThreeGraph.Adj 5 7 := by
  rw [figThreeGraph_adj_iff]; rfl
private lemma adj_figThreeGraph_6_7 : figThreeGraph.Adj 6 7 := by
  rw [figThreeGraph_adj_iff]; rfl

private lemma not_adj_figThreeGraph_of_false {u v : Fin 8} (h : figThreeAdjBool u v = false) :
    ¬ figThreeGraph.Adj u v := by
  rw [figThreeGraph_adj_iff, h]; decide

private lemma adj_edist_le_one {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v ≤ 1 :=
  (Walk.cons h .nil).edist_le

private lemma walk_length_ge_two_of_ne_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (w : G.Walk u v) : 2 ≤ w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ b _ hab w' =>
    cases w' with
    | nil => exact (hnadj hab).elim
    | cons _ _ => simp only [Walk.length_cons]; omega

private lemma edist_ge_two_of_ne_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  exact Nat.cast_le.mpr (walk_length_ge_two_of_ne_not_adj hne hnadj w)

private lemma figThree_edist_1_4 : figThreeGraph.edist 1 4 = 2 := by
  refine le_antisymm ?_ (edist_ge_two_of_ne_not_adj (by decide)
    (not_adj_figThreeGraph_of_false rfl))
  exact (Walk.cons adj_figThreeGraph_1_3 (Walk.cons adj_figThreeGraph_3_4 .nil)).edist_le

private lemma figThree_edist_1_7 : figThreeGraph.edist 1 7 = 2 := by
  refine le_antisymm ?_ (edist_ge_two_of_ne_not_adj (by decide)
    (not_adj_figThreeGraph_of_false rfl))
  exact (Walk.cons adj_figThreeGraph_1_5 (Walk.cons adj_figThreeGraph_5_7 .nil)).edist_le

private lemma figThree_edist_4_7 : (3 : ℕ∞) ≤ figThreeGraph.edist 4 7 := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  cases w with
  | @cons _ b _ h4b w₁ =>
    have hb3 : b = 3 := by
      fin_cases b
      · exact absurd h4b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h4b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h4b (not_adj_figThreeGraph_of_false rfl)
      · rfl
      · exact absurd h4b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h4b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h4b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h4b (not_adj_figThreeGraph_of_false rfl)
    subst hb3
    have hlen : 2 ≤ w₁.length :=
      walk_length_ge_two_of_ne_not_adj (by decide) (not_adj_figThreeGraph_of_false rfl) w₁
    change ((3 : ℕ) : ℕ∞) ≤ ((w₁.length + 1 : ℕ) : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

private lemma figThree_burn_seq_redundant_isBurn :
    figThreeGraph.IsBurningSeq 3 ![1, 4, 7] := by
  rw [isBurningSeq_succ_iff]
  intro y
  fin_cases y
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_0_1.symm).trans (by decide)⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_1_2).trans (by decide)⟩
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_1_3).trans (by decide)⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_1_5).trans (by decide)⟩
  · exact ⟨0, (Walk.cons adj_figThreeGraph_1_5 (Walk.cons adj_figThreeGraph_5_6 .nil)).edist_le⟩
  · exact ⟨2, by simp⟩

/-- In `figThreeGraph`, `![1, 4, 7]` (`(v₂, v₅, v₈)`) is a round-by-round burning sequence of
length `3` whose last source is redundant (`7` is adjacent to `5`, which burned before
round `3`). -/
theorem isRoundBurningSeq_figThreeGraph_redundant :
    figThreeGraph.IsRoundBurningSeq 3 ![1, 4, 7] ∧
      IsRedundantSource figThreeGraph ![1, 4, 7] (Fin.last 2) := by
  have hround : figThreeGraph.IsRoundBurningSeq 3 ![1, 4, 7] := by
    rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
    refine ⟨fun i j ↦ ?_, figThree_burn_seq_redundant_isBurn⟩
    fin_cases i <;> fin_cases j
    · simp
    · simp [figThree_edist_1_4]
    · simp [figThree_edist_1_7]
    · simp [SimpleGraph.edist_comm, figThree_edist_1_4]
    · simp
    · exact le_trans (by decide) figThree_edist_4_7
    · simp [SimpleGraph.edist_comm, figThree_edist_1_7]
    · rw [SimpleGraph.edist_comm]; exact le_trans (by decide) figThree_edist_4_7
    · simp
  refine ⟨hround, (isRedundantSource_last_iff_init_covers hround).mpr fun y ↦ ?_⟩
  fin_cases y
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_0_1.symm).trans (by decide)⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_1_2).trans (by decide)⟩
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_1_3).trans (by decide)⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_1_5).trans (by decide)⟩
  · exact ⟨0, (Walk.cons adj_figThreeGraph_1_5 (Walk.cons adj_figThreeGraph_5_6 .nil)).edist_le⟩
  · exact ⟨0, figThree_edist_1_7.le⟩

private lemma figThree_edist_5_0 : figThreeGraph.edist 5 0 = 2 := by
  refine le_antisymm ?_
    (edist_ge_two_of_ne_not_adj (by decide) (not_adj_figThreeGraph_of_false rfl))
  exact (Walk.cons adj_figThreeGraph_1_5.symm (Walk.cons adj_figThreeGraph_0_1.symm .nil)).edist_le

private lemma figThree_edist_5_4 : figThreeGraph.edist 5 4 = 3 := by
  refine le_antisymm ?_ ?_
  · exact (Walk.cons adj_figThreeGraph_1_5.symm
      (Walk.cons adj_figThreeGraph_1_3 (Walk.cons adj_figThreeGraph_3_4 .nil))).edist_le
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    cases w with
    | @cons _ b _ h5b w₁ =>
      have hb_cases : b = 1 ∨ b = 6 ∨ b = 7 := by
        fin_cases b
        · exact absurd h5b (not_adj_figThreeGraph_of_false rfl)
        · exact Or.inl rfl
        · exact absurd h5b (not_adj_figThreeGraph_of_false rfl)
        · exact absurd h5b (not_adj_figThreeGraph_of_false rfl)
        · exact absurd h5b (not_adj_figThreeGraph_of_false rfl)
        · exact absurd h5b (not_adj_figThreeGraph_of_false rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hlen : 2 ≤ w₁.length := by
        rcases hb_cases with rfl | rfl | rfl <;>
          exact walk_length_ge_two_of_ne_not_adj (by decide)
            (not_adj_figThreeGraph_of_false rfl) w₁
      change ((3 : ℕ) : ℕ∞) ≤ ((w₁.length + 1 : ℕ) : ℕ∞)
      exact Nat.cast_le.mpr (by omega)

private lemma figThree_edist_0_4 : (3 : ℕ∞) ≤ figThreeGraph.edist 0 4 := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  cases w with
  | @cons _ b _ h0b w₁ =>
    have hb1 : b = 1 := by
      fin_cases b
      · exact absurd h0b (not_adj_figThreeGraph_of_false rfl)
      · rfl
      · exact absurd h0b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h0b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h0b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h0b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h0b (not_adj_figThreeGraph_of_false rfl)
      · exact absurd h0b (not_adj_figThreeGraph_of_false rfl)
    subst hb1
    have hlen : 2 ≤ w₁.length :=
      walk_length_ge_two_of_ne_not_adj (by decide) (not_adj_figThreeGraph_of_false rfl) w₁
    change ((3 : ℕ) : ℕ∞) ≤ ((w₁.length + 1 : ℕ) : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

/-- In `figThreeGraph`, `![5, 0, 4]` (`(v₆, v₁, v₅)`) is a round-by-round burning sequence of
length `3` whose last source is not redundant (`4` has no neighbor burned before round `3`). -/
theorem isRoundBurningSeq_figThreeGraph_nonredundant :
    figThreeGraph.IsRoundBurningSeq 3 ![5, 0, 4] ∧
      ¬ IsRedundantSource figThreeGraph ![5, 0, 4] (Fin.last 2) := by
  have hburn : figThreeGraph.IsBurningSeq 3 ![5, 0, 4] := by
    rw [isBurningSeq_succ_iff]
    intro y
    fin_cases y
    · exact ⟨1, by simp⟩
    · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_1_5.symm).trans (by decide)⟩
    · exact ⟨0, (Walk.cons adj_figThreeGraph_1_5.symm
        (Walk.cons adj_figThreeGraph_1_2 .nil)).edist_le⟩
    · exact ⟨0, (Walk.cons adj_figThreeGraph_1_5.symm
        (Walk.cons adj_figThreeGraph_1_3 .nil)).edist_le⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_5_6).trans (by decide)⟩
    · exact ⟨0, (adj_edist_le_one adj_figThreeGraph_5_7).trans (by decide)⟩
  have hround : figThreeGraph.IsRoundBurningSeq 3 ![5, 0, 4] := by
    rw [isRoundBurningSeq_iff_edist_and_isBurningSeq]
    refine ⟨fun i j ↦ ?_, hburn⟩
    fin_cases i <;> fin_cases j
    · simp
    · simp [figThree_edist_5_0]
    · simp [figThree_edist_5_4]; norm_num
    · rw [SimpleGraph.edist_comm]; simp [figThree_edist_5_0]
    · simp
    · exact le_trans (by decide) figThree_edist_0_4
    · rw [SimpleGraph.edist_comm]; simp [figThree_edist_5_4]; norm_num
    · rw [SimpleGraph.edist_comm]; exact le_trans (by decide) figThree_edist_0_4
    · simp
  refine ⟨hround, fun hred ↦ ?_⟩
  obtain ⟨j, hj⟩ := (isRedundantSource_last_iff_init_covers hround).mp hred 4
  fin_cases j
  · have hle : (3 : ℕ∞) ≤ 2 := figThree_edist_5_4.symm.trans_le hj
    exact absurd hle (by decide)
  · have hle : (3 : ℕ∞) ≤ 1 := figThree_edist_0_4.trans hj
    exact absurd hle (by decide)

private lemma card_closedBallFinset_figThree_zero (x : Fin 8) :
    (figThreeGraph.closedBallFinset x 0).card = 1 := by
  simp [closedBallFinset_zero]

private lemma card_closedBallFinset_figThree_one (x : Fin 8) :
    (figThreeGraph.closedBallFinset x 1).card ≤ 5 := by
  rw [closedBallFinset_one_eq_insert_neighborFinset]
  refine (Finset.card_insert_le _ _).trans ?_
  have hdeg : (figThreeGraph.neighborFinset x).card ≤ 4 := by
    have hsub : figThreeGraph.neighborFinset x ⊆
        Finset.univ.filter (fun w : Fin 8 ↦ figThreeAdjBool x w = true) := by
      intro w hw
      rw [mem_neighborFinset, figThreeGraph_adj_iff] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    refine (Finset.card_le_card hsub).trans ?_
    fin_cases x <;> decide
  omega

/-- The burning number of `figThreeGraph` is `3`. -/
theorem burningNumber_figThreeGraph : figThreeGraph.burningNumber = 3 := by
  refine le_antisymm ?_ ?_
  · exact figThreeGraph.burningNumber_le_of_isBurningSeq
      isRoundBurningSeq_figThreeGraph_redundant.1.isBurningSeq
  · by_contra! hlt
    have hle2 : figThreeGraph.burningNumber ≤ 2 := Nat.lt_succ_iff.mp hlt
    obtain ⟨y, hy⟩ := figThreeGraph.exists_isBurningSeq_burningNumber
    obtain ⟨x, hx⟩ := hy.exists_of_le hle2
    have hcard := figThreeGraph.card_burnedFinset_succ_le_sum 1 x
    have huniv : figThreeGraph.burnedFinset (1 + 1) x = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v ↦ by
        rw [mem_burnedFinset]
        exact isBurningSeq_iff.mp hx v
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    have h0 : (figThreeGraph.closedBallFinset (x 0) (1 - (0 : Fin 2).val)).card ≤ 5 :=
      card_closedBallFinset_figThree_one (x 0)
    have h1 : (figThreeGraph.closedBallFinset (x 1) (1 - (1 : Fin 2).val)).card = 1 :=
      card_closedBallFinset_figThree_zero (x 1)
    rw [Fin.sum_univ_two] at hcard
    omega

/-- Pairwise-distance characterization of a burning sequence: for a finite simple graph `G`,
`x : Fin k → V` is a round-by-round burning sequence iff
`|(i : ℤ) - (j : ℤ)| ≤ G.edist (x i) (x j)` for all `i, j : Fin k` and `x` covers `V` by
closed metric balls (`G.IsBurningSeq k x`). -/
theorem alternative_burning_characterization {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (x : Fin k → V) :
    G.IsRoundBurningSeq k x ↔
      (∀ i j : Fin k, (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℕ∞) ≤ G.edist (x i) (x j)) ∧
        G.IsBurningSeq k x :=
  SimpleGraph.isRoundBurningSeq_iff_edist_and_isBurningSeq

/-- Connected specialization of `alternative_burning_characterization` stated with finite integer
graph distances `G.dist`. -/
theorem connected_alternative_burning_characterization {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (x : Fin k → V) :
    G.IsRoundBurningSeq k x ↔
      (∀ i j : Fin k, Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ G.dist (x i) (x j)) ∧
        G.IsBurningSeq k x :=
  hG.isRoundBurningSeq_iff_dist_and_isBurningSeq

end FigThreeBurning

/-! ### 4. Hypergraph Burning Reduction (`2`-Uniform), Lazy Burning, and Comparison Inequality -/

section HypergraphPrelims

open Hypergraph

/-- In a `2`-uniform hypergraph `H`, one step of `H.nonSingletonBurnStep` coincides with one step of
`(H.primalGraph.induce V(H)).burnStep` on `V(H)`. -/
theorem isUniform_two_nonSingletonBurnStep_eq {V : Type*} {H : Hypergraph V}
    (hu : H.IsUniform 2) [Fintype V(H)] (S : Finset V(H)) :
    H.nonSingletonBurnStep (Subtype.val '' (S : Set V(H))) =
      Subtype.val '' (((H.primalGraph.induce V(H)).burnStep S : Finset V(H)) : Set V(H)) := by
  ext v
  simp only [mem_nonSingletonBurnStep, Finset.mem_coe, Set.mem_image,
    SimpleGraph.mem_burnStep, SimpleGraph.induce_adj, primalGraph_adj]
  constructor
  · rintro (⟨⟨u, huV⟩, huS, rfl⟩ | ⟨e, he, hnt, hve, heS⟩)
    · exact ⟨⟨_, huV⟩, Or.inl huS, rfl⟩
    · have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hve
      obtain ⟨w, hw, hwne⟩ := hnt.exists_ne v
      obtain ⟨⟨w', hw'V⟩, hw'S, hw'eq⟩ := heS ⟨hw, hwne⟩
      subst hw'eq
      exact ⟨⟨v, hvV⟩, Or.inr ⟨⟨w', hw'V⟩, hw'S, hwne, e, he, hw, hve⟩, rfl⟩
  · rintro ⟨⟨u, huV⟩, huS | ⟨⟨w, hwV⟩, hwS, hwu, e, he, hwe, hue⟩, rfl⟩
    · exact Or.inl ⟨⟨u, huV⟩, huS, rfl⟩
    · right
      have hef : e.Finite := hu.finite_of_mem he
      have he2 : e.ncard = 2 := hu.ncard_eq he
      have hpair : ({w, u} : Set V) ⊆ e := Set.pair_subset hwe hue
      have hpair_card : ({w, u} : Set V).ncard = 2 := Set.ncard_pair hwu
      have heq : ({w, u} : Set V) = e := Set.eq_of_subset_of_ncard_le hpair (by omega) hef
      refine ⟨e, he, ⟨w, hwe, u, hue, hwu⟩, hue, fun z hz ↦ ?_⟩
      have hz_pair : z ∈ ({w, u} : Set V) := heq ▸ hz.1
      rcases hz_pair with hzw | hzu
      · exact ⟨⟨w, hwV⟩, hwS, hzw.symm⟩
      · exact absurd hzu hz.2

private lemma isUniform_two_burnRoundSet_eq_induce {V : Type*} {H : Hypergraph V}
    (hu : H.IsUniform 2) [Fintype V(H)] {k : ℕ} {x : Fin k → V(H)} (t : ℕ) :
    H.burnRoundSet (fun i ↦ (x i : V)) t =
      Subtype.val '' (((H.primalGraph.induce V(H)).burnRoundSet x t : Finset V(H)) : Set V(H)) := by
  classical
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Hypergraph.burnRoundSet_succ, SimpleGraph.burnRoundSet_succ, Finset.coe_union,
      Set.image_union, ih, isUniform_two_nonSingletonBurnStep_eq hu]
    congr 1
    split_ifs with h <;> simp

/-- For every `2`-uniform hypergraph `H` on a finite vertex set `V(H)`, hypergraph burning reduces
to graph burning on the induced primal graph `H.primalGraph.induce V(H)`:
`H.burningNumber = (H.primalGraph.induce V(H)).burningNumber`. -/
theorem isUniform_two_burningNumber_eq_primalGraph_induce {V : Type*} {H : Hypergraph V}
    (hu : H.IsUniform 2) [Fintype V(H)] :
    H.burningNumber = (H.primalGraph.induce V(H)).burningNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := (H.primalGraph.induce V(H)).exists_isRoundBurningSeq_burningNumber
    refine H.burningNumber_le_of_isBurningSeq
      (k := (H.primalGraph.induce V(H)).burningNumber) (x := fun i ↦ (x i : V)) ?_
    rw [Hypergraph.isBurningSeq_iff]
    refine ⟨fun t ↦ ⟨(x t).2, ?_⟩, fun v hv ↦ ?_⟩
    · rw [isUniform_two_burnRoundSet_eq_induce hu t.val]
      simpa [Subtype.val_injective.mem_set_image] using hx.1 t
    · rw [isUniform_two_burnRoundSet_eq_induce hu, Set.mem_image]
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      rw [hx.2]
      exact Finset.mem_univ _
  · obtain ⟨x, hx⟩ := H.exists_isBurningSeq_burningNumber (V(H).toFinite)
    let x' : Fin H.burningNumber → V(H) := fun i ↦ ⟨x i, (hx.1 i).1⟩
    have hx' : (H.primalGraph.induce V(H)).IsRoundBurningSeq H.burningNumber x' := by
      have hxval : (fun i ↦ (x' i : V)) = x := rfl
      rw [SimpleGraph.isRoundBurningSeq_def]
      refine ⟨fun t ht ↦ ?_, Finset.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
      · apply (hx.1 t).2
        rw [← hxval, isUniform_two_burnRoundSet_eq_induce hu]
        exact ⟨x' t, ht, rfl⟩
      · have hv_mem : (v : V) ∈ H.burnRoundSet (fun i ↦ (x' i : V)) H.burningNumber :=
          hxval ▸ hx.2 v.2
        rw [isUniform_two_burnRoundSet_eq_induce hu] at hv_mem
        obtain ⟨w, hw, hweq⟩ := hv_mem
        exact Subtype.ext hweq ▸ hw
    rw [SimpleGraph.burningNumber_eq_sInf_isRoundBurningSeq]
    exact Nat.sInf_le ⟨x', hx'⟩

/-- A 4-vertex hypergraph on `Fin 4` (`v₁ ↦ 0, v₂ ↦ 1, v₃ ↦ 2, v₄ ↦ 3`) with hyperedges
`h₁ = {0, 1, 2}`, `h₂ = {1, 3}`, and `h₃ = {2, 3}`. -/
def figOneHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {1, 3}, {2, 3}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional characterization of the vertex set of `figOneHypergraph`. -/
lemma figOneHypergraph_vertexSet : V(figOneHypergraph) = Set.univ := rfl

/-- Definitional characterization of the edge set of `figOneHypergraph`. -/
lemma figOneHypergraph_edgeSet :
    E(figOneHypergraph) = ({({0, 1, 2} : Set (Fin 4)), {1, 3}, {2, 3}} : Set (Set (Fin 4))) := rfl

/-- Round 1 of the lazy burning process on `figOneHypergraph` from `{1}` burns `{1, 3}`
(`v₄` is burned by `h₂`). -/
theorem lazyBurnStep_figOneHypergraph_round_one :
    figOneHypergraph.lazyBurnStep {1} = {1, 3} := by
  ext v
  simp only [mem_lazyBurnStep, figOneHypergraph_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases v
  · constructor
    · rintro (h | ⟨e, rfl | rfl | rfl, h0, hsub⟩)
      · exact absurd h (by decide)
      · have h2 : (2 : Fin 4) ∈ ({1} : Set (Fin 4)) := hsub ⟨by simp, by decide⟩
        simp at h2
      · simp at h0
      · simp at h0
    · rintro (h | h) <;> simp at h
  · simp
  · constructor
    · rintro (h | ⟨e, rfl | rfl | rfl, h2, hsub⟩)
      · exact absurd h (by decide)
      · have h0 : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := hsub ⟨by simp, by decide⟩
        simp at h0
      · simp at h2
      · have h3 : (3 : Fin 4) ∈ ({1} : Set (Fin 4)) := hsub ⟨by simp, by decide⟩
        simp at h3
    · rintro (h | h) <;> simp at h
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr ⟨{1, 3}, Or.inr (Or.inl rfl), by simp, ?_⟩⟩
    intro x hx
    rcases hx with ⟨rfl | rfl, hxne⟩
    · rfl
    · exact absurd rfl hxne

/-- Round 2 of the lazy burning process on `figOneHypergraph` from `{1}` burns `{1, 2, 3}`
(`v₃` is burned by `h₃`). -/
theorem lazyBurnStep_figOneHypergraph_round_two :
    (figOneHypergraph.lazyBurnStep)^[2] {1} = {1, 2, 3} := by
  rw [Function.iterate_succ_apply', Function.iterate_one, lazyBurnStep_figOneHypergraph_round_one]
  ext v
  simp only [mem_lazyBurnStep, figOneHypergraph_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases v
  · constructor
    · rintro (h | ⟨e, rfl | rfl | rfl, h0, hsub⟩)
      · exact absurd h (by decide)
      · have h2 : (2 : Fin 4) ∈ ({1, 3} : Set (Fin 4)) := hsub ⟨by simp, by decide⟩
        simp at h2
      · simp at h0
      · simp at h0
    · rintro (h | h | h) <;> simp at h
  · simp
  · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ Or.inr ⟨{2, 3}, Or.inr (Or.inr rfl), by simp, ?_⟩⟩
    intro x hx
    rcases hx with ⟨rfl | rfl, hxne⟩
    · exact absurd rfl hxne
    · exact Or.inr rfl
  · simp

/-- Round 3 of the lazy burning process on `figOneHypergraph` from `{1}` burns `{0, 1, 2, 3}`
(`v₁` is burned by `h₁`). -/
theorem lazyBurnStep_figOneHypergraph_round_three :
    (figOneHypergraph.lazyBurnStep)^[3] {1} = Set.univ := by
  rw [Function.iterate_succ_apply', lazyBurnStep_figOneHypergraph_round_two]
  ext v
  simp only [mem_lazyBurnStep, figOneHypergraph_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_univ, iff_true]
  fin_cases v
  · refine Or.inr ⟨{0, 1, 2}, Or.inl rfl, by simp, fun x hx ↦ ?_⟩
    rcases hx with ⟨rfl | rfl | rfl, hxne⟩
    · exact absurd rfl hxne
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · simp
  · simp
  · simp

/-- `{1}` (`{v₂}`) is a lazy burning set of `figOneHypergraph`. -/
theorem isLazyBurningSet_figOneHypergraph_singleton_one :
    figOneHypergraph.IsLazyBurningSet {1} := by
  refine ⟨Set.subset_univ _, fun v _ ↦ ?_⟩
  rw [mem_lazyBurnClosure]
  exact ⟨3, by rw [lazyBurnStep_figOneHypergraph_round_three]; exact Set.mem_univ v⟩

/-- The lazy burning number of `figOneHypergraph` is `1`. -/
theorem lazyBurningNumber_figOneHypergraph : figOneHypergraph.lazyBurningNumber = 1 := by
  refine le_antisymm ?_ ?_
  · exact (figOneHypergraph.lazyBurningNumber_le_of_isLazyBurningSet
      isLazyBurningSet_figOneHypergraph_singleton_one).trans_eq (Set.ncard_singleton (1 : Fin 4))
  · refine figOneHypergraph.one_le_lazyBurningNumber_of_nontrivial_edges (Set.toFinite _)
      ⟨0, Set.mem_univ 0⟩ ?_
    rintro e (rfl | rfl | rfl) _
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · exact ⟨1, by simp, 3, by simp, by decide⟩
    · exact ⟨2, by simp, 3, by simp, by decide⟩

/-- For every `2`-uniform hypergraph `H` with finite vertex set, `b_L(H)` equals the number of
connected components `H.componentCount`. -/
theorem isUniform_two_lazyBurningNumber_eq_componentCount {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hu : H.IsUniform 2) :
    H.lazyBurningNumber = H.componentCount :=
  hu.lazyBurningNumber_eq_componentCount hV

/-- Component-by-component evaluation of `2`-uniform lazy burning: for an enumeration
`c : Fin k ≃ H.components`, each component `H.induce (c i)` has lazy burning number `1`, and
`b_L(H) = ∑ i : Fin k, b_L(H.induce (c i)) = k`. -/
theorem isUniform_two_lazyBurningNumber_eq_sum_fin_components {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hu : H.IsUniform 2) {k : ℕ} (c : Fin k ≃ H.components) :
    (∀ i : Fin k, (H.induce (c i).1).lazyBurningNumber = 1) ∧
      H.lazyBurningNumber = ∑ i : Fin k, (H.induce (c i).1).lazyBurningNumber ∧
      H.lazyBurningNumber = k := by
  have hcomp : ∀ i : Fin k, (H.induce (c i).1).lazyBurningNumber = 1 := fun i ↦ by
    have hCi : (c i).1 ∈ H.components := (c i).2
    have hVC : V(H.induce (c i).1).Finite := by
      rw [H.induce_vertexSet_of_mem_components hCi]
      exact hV.subset (H.subset_vertexSet_of_mem_components hCi)
    have hconn : (H.induce (c i).1).IsConnected := H.isConnected_induce_of_mem_components hCi
    have huC : (H.induce (c i).1).IsUniform 2 :=
      fun e he ↦ hu e (mem_induce_edgeSet_iff.mp he).1
    exact hconn.lazyBurningNumber_eq_one_of_isUniform_two hVC huC
  have hcount : H.componentCount = k := by
    let _ := hV.fintype
    let _ := (H.finite_components hV).fintype
    rw [componentCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← Fintype.card_fin k]
    exact (Fintype.card_congr c).symm
  have hbl : H.lazyBurningNumber = k := (hu.lazyBurningNumber_eq_componentCount hV).trans hcount
  refine ⟨hcomp, ?_, hbl⟩
  simp [hcomp, hbl]

/-- Lazy burning lower bound: for every hypergraph `H` on a finite vertex set `V(H)`,
`b_L(H) ≤ b(H)`. -/
theorem hypergraph_lazyBurningNumber_le_burningNumber {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) :
    H.lazyBurningNumber ≤ H.burningNumber :=
  H.lazyBurningNumber_le_burningNumber hV

end HypergraphPrelims

end Papers.arxiv_2602_13149
