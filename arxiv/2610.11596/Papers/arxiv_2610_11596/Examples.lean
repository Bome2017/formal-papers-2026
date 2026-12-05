module

/- Source paper attribution (adapted work):
   Adapted from: Oleksiy Dovgoshey and Olga Rovenska, "On the Graph Corresponding
   to Center of Distances of Metric Space", arXiv:2610.11596 (v1),
   https://arxiv.org/abs/2610.11596. Copyright (c) 2026 Oleksiy Dovgoshey and
   Olga Rovenska, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2610_11596.Diametrical

/-!
# Central Graph Examples and Ultrametric Cardinality Bounds

This module formalizes under standard Lean axioms the classification of graphs of order `3` and
central graphs of three-point metric spaces, the minimal `4`-central four-point metric space, and
the finite ultrametric cardinality bound together with its equality characterization and binary
hypercube sharpness witness.

## Main declarations

- **Graphs of order `3` and three-point central graphs**:
  `Papers.arxiv_2610_11596.fig1Graph1`,
  `Papers.arxiv_2610_11596.fig1Graph1_def`,
  `Papers.arxiv_2610_11596.fig1Graph1_adj`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_fig1Graph1`,
  `Papers.arxiv_2610_11596.fig1Graph2`,
  `Papers.arxiv_2610_11596.fig1Graph2_def`,
  `Papers.arxiv_2610_11596.fig1Graph2_adj`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_fig1Graph2`,
  `Papers.arxiv_2610_11596.fig1Graph3`,
  `Papers.arxiv_2610_11596.fig1Graph3_def`,
  `Papers.arxiv_2610_11596.fig1Graph3_adj`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_fig1Graph3`,
  `Papers.arxiv_2610_11596.fig1Graph4`,
  `Papers.arxiv_2610_11596.fig1Graph4_def`,
  `Papers.arxiv_2610_11596.fig1Graph4_adj`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_fig1Graph4`,
  `Papers.arxiv_2610_11596.fig1_classification`,
  `Papers.arxiv_2610_11596.three_point_centralGraph_iso_pathGraph_or_cycleGraph`,
  `Papers.arxiv_2610_11596.card_threePointReal`,
  `Papers.arxiv_2610_11596.centerOfDistances_threePointReal`,
  `Papers.arxiv_2610_11596.centralGraph_threePointReal_iso_pathGraph`,
  `Papers.arxiv_2610_11596.DiscreteMetric`,
  `Papers.arxiv_2610_11596.discreteMetricEquiv`,
  `Papers.arxiv_2610_11596.card_discreteMetric`,
  `Papers.arxiv_2610_11596.discreteMetric_dist_def`,
  `Papers.arxiv_2610_11596.discreteMetric_dist_of_ne`,
  `Papers.arxiv_2610_11596.centralGraph_discreteMetric_eq_top`,
  `Papers.arxiv_2610_11596.centralGraph_discreteMetric_fin_three_iso_cycleGraph`.
- **Minimal `4`-central four-point metric space**:
  `Papers.arxiv_2610_11596.fig2Dist`,
  `Papers.arxiv_2610_11596.fig2Dist_def`,
  `Papers.arxiv_2610_11596.Fig2Space`,
  `Papers.arxiv_2610_11596.fig2SpaceEquivFin4`,
  `Papers.arxiv_2610_11596.fig2Space_dist_def`,
  `Papers.arxiv_2610_11596.fig2Space_dist_mk`,
  `Papers.arxiv_2610_11596.card_fig2Space`,
  `Papers.arxiv_2610_11596.distanceSet_fig2Space`,
  `Papers.arxiv_2610_11596.centerOfDistances_fig2Space`,
  `Papers.arxiv_2610_11596.centralGraph_fig2Space_eq_top`,
  `Papers.arxiv_2610_11596.isKCentral_fig2Space_four`,
  `Papers.arxiv_2610_11596.nonempty_of_finite_centerOfDistances`,
  `Papers.arxiv_2610_11596.enatCard_fig2Space_le_of_isKCentral_four`,
  `Papers.arxiv_2610_11596.card_fig2Space_le_of_isKCentral_four`.
- **Ultrametric cardinality bound, equality completeness, and sharpness witness**:
  `Papers.arxiv_2610_11596.two_pow_ncard_centerOfDistances_sub_one_le_card`,
  `Papers.arxiv_2610_11596.two_pow_sub_one_le_card_of_isKCentral_ultrametric`,
  `Papers.arxiv_2610_11596.enatCard_two_pow_sub_one_le_of_isKCentral_ultrametric`,
  `Papers.arxiv_2610_11596.distanceSet_eq_centerOfDistances_of_card_eq_two_pow`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_of_card_eq_two_pow`,
  `Papers.arxiv_2610_11596.ncard_distanceSet_eq_of_card_eq_two_pow`,
  `Papers.arxiv_2610_11596.BinaryCubeUltrametric`,
  `Papers.arxiv_2610_11596.binaryCubeZeroEquiv`,
  `Papers.arxiv_2610_11596.binaryCubeSuccEquiv`,
  `Papers.arxiv_2610_11596.binaryCubeDist`,
  `Papers.arxiv_2610_11596.binaryCubeUltrametric_dist_def`,
  `Papers.arxiv_2610_11596.card_binaryCubeUltrametric`,
  `Papers.arxiv_2610_11596.distanceSet_binaryCubeUltrametric`,
  `Papers.arxiv_2610_11596.centerOfDistances_binaryCubeUltrametric`,
  `Papers.arxiv_2610_11596.ncard_centerOfDistances_binaryCubeUltrametric`,
  `Papers.arxiv_2610_11596.isKCentral_binaryCubeUltrametric`,
  `Papers.arxiv_2610_11596.card_binaryCubeUltrametric_eq_two_pow`,
  `Papers.arxiv_2610_11596.centralGraph_binaryCubeUltrametric_eq_top`.

## Source correspondence

Corresponds to Oleksiy Dovgoshey and Olga Rovenska, *"On the Graph Corresponding to Center of
Distances of Metric Space"*, `arXiv:2610.11596v1`:
- Section 3, Figure 1: `Papers.arxiv_2610_11596.fig1Graph1`–`fig1Graph4`,
  `Papers.arxiv_2610_11596.fig1_classification`.
- Section 3, Example 3.3:
  `Papers.arxiv_2610_11596.three_point_centralGraph_iso_pathGraph_or_cycleGraph`,
  `Papers.arxiv_2610_11596.centralGraph_threePointReal_iso_pathGraph`,
  `Papers.arxiv_2610_11596.centralGraph_discreteMetric_fin_three_iso_cycleGraph`.
- Section 3, Figure 2 and Example 3.6:
  `Papers.arxiv_2610_11596.Fig2Space`,
  `Papers.arxiv_2610_11596.centralGraph_fig2Space_eq_top`,
  `Papers.arxiv_2610_11596.isKCentral_fig2Space_four`,
  `Papers.arxiv_2610_11596.enatCard_fig2Space_le_of_isKCentral_four`,
  `Papers.arxiv_2610_11596.card_fig2Space_le_of_isKCentral_four`.
- Section 3, Example 3.7 (`\label{rbhjjsa}`, citing `[DJKKR2026, Lemma 3.8]`):
  `Papers.arxiv_2610_11596.distanceSet_eq_centerOfDistances_of_card_eq_two_pow`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_of_card_eq_two_pow`,
  `Papers.arxiv_2610_11596.ncard_distanceSet_eq_of_card_eq_two_pow`.
- Section 4, Problem 4.3 and the ultrametric cardinality bound
  `[DovgosheyRovenska2026]`, `[DJKKR2026]`:
  `Papers.arxiv_2610_11596.two_pow_ncard_centerOfDistances_sub_one_le_card`,
  `Papers.arxiv_2610_11596.two_pow_sub_one_le_card_of_isKCentral_ultrametric`,
  `Papers.arxiv_2610_11596.enatCard_two_pow_sub_one_le_of_isKCentral_ultrametric`,
  `Papers.arxiv_2610_11596.BinaryCubeUltrametric`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11596

/-! ### 1. Graphs of Order 3 and Three-Point Central Graphs -/

section OrderThreeGraphs

/-- The edgeless simple graph on `Fin 3`. -/
def fig1Graph1 : SimpleGraph (Fin 3) := ⊥

/-- Definitional expansion of `fig1Graph1`. -/
lemma fig1Graph1_def : fig1Graph1 = ⊥ := rfl

/-- Adjacency characterization for `fig1Graph1`. -/
@[simp]
lemma fig1Graph1_adj {u v : Fin 3} : fig1Graph1.Adj u v ↔ False := Iff.rfl

/-- Decidable adjacency instance for `fig1Graph1`. -/
instance instDecidableRelFig1Graph1Adj : DecidableRel fig1Graph1.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable False)

/-- The edge set of `fig1Graph1` is empty. -/
lemma fig1Graph1_edgeSet : fig1Graph1.edgeSet = ∅ := by
  ext e
  induction e using Sym2.ind with | _ _ _ =>
  simp [fig1Graph1_def]

/-- The edge count of `fig1Graph1` is `0`. -/
theorem ncard_edgeSet_fig1Graph1 : fig1Graph1.edgeSet.ncard = 0 := by
  simp [fig1Graph1_edgeSet]

/-- The simple graph on `Fin 3` with the single edge `{0, 1}`. -/
def fig1Graph2 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- Definitional expansion of `fig1Graph2`. -/
lemma fig1Graph2_def :
    fig1Graph2 = SimpleGraph.fromRel fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := rfl

/-- Adjacency characterization for `fig1Graph2`. -/
@[simp]
lemma fig1Graph2_adj {u v : Fin 3} :
    fig1Graph2.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [fig1Graph2_def, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency instance for `fig1Graph2`. -/
instance instDecidableRelFig1Graph2Adj : DecidableRel fig1Graph2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ fig1Graph2_adj

/-- The edge set of `fig1Graph2` is `{s(0, 1)}`. -/
lemma fig1Graph2_edgeSet : fig1Graph2.edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  fin_cases u <;> fin_cases v <;> simp

/-- The edge count of `fig1Graph2` is `1`. -/
theorem ncard_edgeSet_fig1Graph2 : fig1Graph2.edgeSet.ncard = 1 := by
  simp [fig1Graph2_edgeSet]

/-- The path graph `P₃` on `Fin 3`. -/
def fig1Graph3 : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3

/-- Definitional expansion of `fig1Graph3`. -/
lemma fig1Graph3_def : fig1Graph3 = SimpleGraph.pathGraph 3 := rfl

/-- Adjacency characterization for `fig1Graph3`. -/
@[simp]
lemma fig1Graph3_adj {u v : Fin 3} :
    fig1Graph3.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val :=
  SimpleGraph.pathGraph_adj

/-- Decidable adjacency instance for `fig1Graph3`. -/
instance instDecidableRelFig1Graph3Adj : DecidableRel fig1Graph3.Adj :=
  fun _ _ ↦ decidable_of_iff' _ fig1Graph3_adj

/-- The edge set of `fig1Graph3` is `{s(0, 1), s(1, 2)}`. -/
lemma fig1Graph3_edgeSet : fig1Graph3.edgeSet = {s(0, 1), s(1, 2)} := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  fin_cases u <;> fin_cases v <;> simp

/-- The edge count of `fig1Graph3` is `2`. -/
theorem ncard_edgeSet_fig1Graph3 : fig1Graph3.edgeSet.ncard = 2 := by
  rw [fig1Graph3_edgeSet]
  refine Set.ncard_pair ?_
  decide

/-- The cycle graph `C₃` on `Fin 3`. -/
def fig1Graph4 : SimpleGraph (Fin 3) := SimpleGraph.cycleGraph 3

/-- Definitional expansion of `fig1Graph4`. -/
lemma fig1Graph4_def : fig1Graph4 = SimpleGraph.cycleGraph 3 := rfl

/-- Adjacency characterization for `fig1Graph4`. -/
@[simp]
lemma fig1Graph4_adj {u v : Fin 3} : fig1Graph4.Adj u v ↔ u ≠ v := by
  rw [fig1Graph4_def, SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]

/-- Decidable adjacency instance for `fig1Graph4`. -/
instance instDecidableRelFig1Graph4Adj : DecidableRel fig1Graph4.Adj :=
  fun _ _ ↦ decidable_of_iff' _ fig1Graph4_adj

/-- The edge set of `fig1Graph4` is `{s(0, 1), s(1, 2), s(0, 2)}`. -/
lemma fig1Graph4_edgeSet : fig1Graph4.edgeSet = {s(0, 1), s(1, 2), s(0, 2)} := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  fin_cases u <;> fin_cases v <;> simp

/-- The edge count of `fig1Graph4` is `3`. -/
theorem ncard_edgeSet_fig1Graph4 : fig1Graph4.edgeSet.ncard = 3 := by
  rw [fig1Graph4_edgeSet]
  have h0 : s((0 : Fin 3), (1 : Fin 3)) ∉ ({s(1, 2), s(0, 2)} : Set (Sym2 (Fin 3))) := by decide
  have h1 : s((1 : Fin 3), (2 : Fin 3)) ≠ s(0, 2) := by decide
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_pair h1]

private lemma iso_of_equiv_fin_three (H G : SimpleGraph (Fin 3)) (e : Fin 3 ≃ Fin 3)
    (h01 : H.Adj 0 1 ↔ G.Adj (e 0) (e 1)) (h02 : H.Adj 0 2 ↔ G.Adj (e 0) (e 2))
    (h12 : H.Adj 1 2 ↔ G.Adj (e 1) (e 2)) : Nonempty (H ≃g G) := by
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> dsimp
  · simp
  · exact h01.symm
  · exact h02.symm
  · simpa only [H.adj_comm 1 0, G.adj_comm (e 1) (e 0)] using h01.symm
  · simp
  · exact h12.symm
  · simpa only [H.adj_comm 2 0, G.adj_comm (e 2) (e 0)] using h02.symm
  · simpa only [H.adj_comm 2 1, G.adj_comm (e 2) (e 1)] using h12.symm
  · simp

private lemma exists_iso_fig1_fin_three (H : SimpleGraph (Fin 3)) :
    ∃ i : Fin 4, Nonempty (H ≃g ![fig1Graph1, fig1Graph2, fig1Graph3, fig1Graph4] i) := by
  classical
  by_cases h01 : H.Adj 0 1 <;> by_cases h02 : H.Adj 0 2 <;> by_cases h12 : H.Adj 1 2
  · exact ⟨3, iso_of_equiv_fin_three H fig1Graph4 (Equiv.refl _)
      (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h12 (by decide))⟩
  · exact ⟨2, iso_of_equiv_fin_three H fig1Graph3 (Equiv.swap 0 1)
      (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h12 (by decide))⟩
  · exact ⟨2, iso_of_equiv_fin_three H fig1Graph3 (Equiv.refl _)
      (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h12 (by decide))⟩
  · exact ⟨1, iso_of_equiv_fin_three H fig1Graph2 (Equiv.refl _)
      (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h12 (by decide))⟩
  · exact ⟨2, iso_of_equiv_fin_three H fig1Graph3 (Equiv.swap 1 2)
      (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h12 (by decide))⟩
  · exact ⟨1, iso_of_equiv_fin_three H fig1Graph2 (Equiv.swap 1 2)
      (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h12 (by decide))⟩
  · exact ⟨1, iso_of_equiv_fin_three H fig1Graph2 (Equiv.swap 0 2)
      (iff_of_false h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h12 (by decide))⟩
  · exact ⟨0, iso_of_equiv_fin_three H fig1Graph1 (Equiv.refl _)
      (iff_of_false h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h12 (by decide))⟩

/-- Every simple graph on a `3`-element vertex type is isomorphic to one and only one of the four
canonical graphs of order `3` (`fig1Graph1`, `fig1Graph2`, `fig1Graph3`, `fig1Graph4`). -/
theorem fig1_classification {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 3) :
    ∃! i : Fin 4, Nonempty (G ≃g ![fig1Graph1, fig1Graph2, fig1Graph3, fig1Graph4] i) := by
  let e : V ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ G.Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ G.irrefl h⟩ }
  have heGH : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change G.Adj (e.symm (e u)) (e.symm (e v)) ↔ G.Adj u v
        simp }
  obtain ⟨i, ⟨hi⟩⟩ := exists_iso_fig1_fin_three H
  refine ⟨i, ⟨heGH.trans hi⟩, fun j ⟨hj⟩ ↦ ?_⟩
  have h1 := ncard_edgeSet_congr (heGH.trans hi)
  have h2 := ncard_edgeSet_congr hj
  have hEq :
      (![fig1Graph1, fig1Graph2, fig1Graph3, fig1Graph4] j).edgeSet.ncard =
        (![fig1Graph1, fig1Graph2, fig1Graph3, fig1Graph4] i).edgeSet.ncard :=
    h2.symm.trans h1
  fin_cases i <;> fin_cases j <;>
    simp_all [ncard_edgeSet_fig1Graph1, ncard_edgeSet_fig1Graph2,
      ncard_edgeSet_fig1Graph3, ncard_edgeSet_fig1Graph4]

/-- Any nonempty central graph of a three-point metric space is isomorphic either to `pathGraph 3`
or to `cycleGraph 3`. -/
theorem three_point_centralGraph_iso_pathGraph_or_cycleGraph (Y : Type*) [MetricSpace Y]
    [Fintype Y] (hcard : Fintype.card Y = 3) (hne : centralGraph Y ≠ ⊥) :
    Nonempty (centralGraph Y ≃g SimpleGraph.pathGraph 3) ∨
      Nonempty (centralGraph Y ≃g SimpleGraph.cycleGraph 3) := by
  have : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, ⟨hi⟩, _⟩ := fig1_classification (centralGraph Y) hcard
  fin_cases i
  · exfalso
    change centralGraph Y ≃g fig1Graph1 at hi
    obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
    have hadj : fig1Graph1.Adj (hi u) (hi v) := (hi.map_rel_iff).mpr huv
    simp at hadj
  · exfalso
    change centralGraph Y ≃g fig1Graph2 at hi
    have hnb : (fig1Graph2.neighborSet 2).ncard = 0 := by
      have hempty : fig1Graph2.neighborSet 2 = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, fig1Graph2_adj, Set.mem_empty_iff_false, iff_false]
        fin_cases w <;> decide
      simp [hempty]
    have hdeg := ncard_neighborSet_congr hi (hi.symm 2)
    rw [hi.apply_symm_apply, hnb] at hdeg
    have h1 := one_le_ncard_neighborSet_centralGraph_of_ne_bot Y hne (hi.symm 2)
    omega
  · exact Or.inl ⟨hi⟩
  · exact Or.inr ⟨hi⟩

/-- The three-point real subspace `{0, 1, 2} ⊆ ℝ` has cardinality `3`. -/
theorem card_threePointReal : Nat.card ({0, 1, 2} : Set ℝ) = 3 := by
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]

/-- The center of distances of the three-point real subspace `{0, 1, 2} ⊆ ℝ` is `{0, 1}`. -/
theorem centerOfDistances_threePointReal :
    centerOfDistances ({0, 1, 2} : Set ℝ) = {0, 1} := by
  let S : Set ℝ := {0, 1, 2}
  ext t
  rw [mem_centerOfDistances_iff]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨⟨y, hy⟩, hyd⟩ := hall ⟨1, by simp⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rw [Subtype.dist_eq, Real.dist_eq] at hyd
    rcases hy with rfl | rfl | rfl <;> norm_num at hyd <;> simp [← hyd]
  · intro ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact mem_centerOfDistances_iff.mp (zero_mem_centerOfDistances S)
    · refine ⟨by norm_num, fun ⟨p, hp⟩ ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨⟨1, by simp⟩, by norm_num [Subtype.dist_eq, Real.dist_eq]⟩
      · exact ⟨⟨0, by simp⟩, by norm_num [Subtype.dist_eq, Real.dist_eq]⟩
      · exact ⟨⟨1, by simp⟩, by norm_num [Subtype.dist_eq, Real.dist_eq]⟩

/-- The central graph of `{0, 1, 2} ⊆ ℝ` is isomorphic to `pathGraph 3`. -/
theorem centralGraph_threePointReal_iso_pathGraph :
    Nonempty (centralGraph ({0, 1, 2} : Set ℝ) ≃g SimpleGraph.pathGraph 3) := by
  let S : Set ℝ := {0, 1, 2}
  let toVertex : Fin 3 → S
    | 0 => ⟨0, by simp [S]⟩
    | 1 => ⟨1, by simp [S]⟩
    | 2 => ⟨2, by simp [S]⟩
  let ofVertex : S → Fin 3 := fun x ↦
    if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2
  have hleft : Function.LeftInverse ofVertex toVertex := by
    intro i
    fin_cases i <;> simp [toVertex, ofVertex]
  have hright : Function.RightInverse ofVertex toVertex := by
    rintro ⟨x, hx⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [toVertex, ofVertex]
  refine ⟨RelIso.symm
    { toEquiv := ⟨toVertex, ofVertex, hleft, hright⟩
      map_rel_iff' := by
        intro i j
        simp only [Equiv.coe_fn_mk, centralGraph_adj, centerOfDistances_threePointReal,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases i <;> fin_cases j <;>
          simp [toVertex, SimpleGraph.pathGraph_adj, Subtype.dist_eq, Real.dist_eq] <;> norm_num }⟩

/-- A type wrapper equipping `α` with the `{0, 1}` discrete metric. -/
@[ext]
structure DiscreteMetric (α : Type*) where
  /-- The underlying point of `α`. -/
  val : α

/-- The canonical bijection between `DiscreteMetric α` and `α`. -/
def discreteMetricEquiv (α : Type*) : DiscreteMetric α ≃ α where
  toFun := DiscreteMetric.val
  invFun := DiscreteMetric.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `discreteMetricEquiv`. -/
@[simp]
lemma discreteMetricEquiv_apply {α : Type*} (x : DiscreteMetric α) :
    discreteMetricEquiv α x = x.val := rfl

/-- Evaluation of `(discreteMetricEquiv α).symm`. -/
@[simp]
lemma discreteMetricEquiv_symm_apply {α : Type*} (a : α) :
    (discreteMetricEquiv α).symm a = ⟨a⟩ := rfl

/-- Decidable equality on `DiscreteMetric α`. -/
instance instDecidableEqDiscreteMetric {α : Type*} [DecidableEq α] :
    DecidableEq (DiscreteMetric α) :=
  (discreteMetricEquiv α).decidableEq

/-- `Fintype` instance on `DiscreteMetric α`. -/
instance instFintypeDiscreteMetric {α : Type*} [Fintype α] :
    Fintype (DiscreteMetric α) :=
  Fintype.ofEquiv α (discreteMetricEquiv α).symm

/-- `DiscreteMetric α` has the same cardinality as `α`. -/
theorem card_discreteMetric (α : Type*) [Fintype α] :
    Fintype.card (DiscreteMetric α) = Fintype.card α :=
  Fintype.card_congr (discreteMetricEquiv α)

/-- `Nonempty` instance on `DiscreteMetric α`. -/
instance instNonemptyDiscreteMetric {α : Type*} [Nonempty α] :
    Nonempty (DiscreteMetric α) :=
  ⟨⟨Classical.arbitrary α⟩⟩

/-- `Nontrivial` instance on `DiscreteMetric α`. -/
instance instNontrivialDiscreteMetric {α : Type*} [Nontrivial α] :
    Nontrivial (DiscreteMetric α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg DiscreteMetric.val h)⟩⟩

/-- The `{0, 1}` discrete metric space structure on `DiscreteMetric α`. -/
instance instMetricSpaceDiscreteMetric {α : Type*} [DecidableEq α] :
    MetricSpace (DiscreteMetric α) :=
  @MetricSpace.ofDistTopology (DiscreteMetric α) ⊥
    (fun x y ↦ if x = y then 0 else 1)
    (fun _ ↦ by simp)
    (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxz : x = z
      · subst hxz
        simp only [ite_true]
        split_ifs <;> norm_num
      · by_cases hxy : x = y <;> by_cases hyz : y = z
        · exact False.elim (hxz (hxy.trans hyz))
        · simp [hxy, hyz]
        · simp [hxz, hyz]
        · simp [hxz, hxy, hyz])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      by_cases hxy : x = y
      · rwa [← hxy]
      · simp [hxy] at hy⟩, fun _ ↦ trivial⟩)
    (fun x y h ↦ by
      by_contra hne
      simp [hne] at h)

/-- Definitional formula for the distance on `DiscreteMetric α`. -/
lemma discreteMetric_dist_def {α : Type*} [DecidableEq α] (x y : DiscreteMetric α) :
    dist x y = if x = y then (0 : ℝ) else 1 := rfl

/-- Distance between distinct points in `DiscreteMetric α` equals `1`. -/
@[simp]
lemma discreteMetric_dist_of_ne {α : Type*} [DecidableEq α] {x y : DiscreteMetric α}
    (h : x ≠ y) : dist x y = 1 := by
  simp [discreteMetric_dist_def, h]

/-- `DiscreteMetric α` satisfies the ultrametric inequality. -/
instance instIsUltrametricDistDiscreteMetric {α : Type*} [DecidableEq α] :
    IsUltrametricDist (DiscreteMetric α) where
  dist_triangle_max x y z := by
    rw [discreteMetric_dist_def, discreteMetric_dist_def, discreteMetric_dist_def]
    by_cases hxz : x = z
    · subst hxz
      simp only [ite_true]
      split_ifs <;> norm_num
    · by_cases hxy : x = y <;> by_cases hyz : y = z
      · exact False.elim (hxz (hxy.trans hyz))
      · simp [hxy, hyz]
      · simp [hxz, hyz]
      · simp [hxz, hxy, hyz]

/-- The central graph of any nontrivial `DiscreteMetric α` is complete. -/
theorem centralGraph_discreteMetric_eq_top (α : Type*) [DecidableEq α] [Nontrivial α] :
    centralGraph (DiscreteMetric α) = ⊤ := by
  have : Nonempty (DiscreteMetric α) := ⟨⟨Classical.arbitrary α⟩⟩
  rw [centralGraph_eq_top_iff]
  apply Set.Subset.antisymm _ (centerOfDistances_subset_distanceSet _)
  intro t ht
  obtain ⟨x, y, hxy⟩ := mem_distanceSet_iff.mp ht
  by_cases h : x = y
  · subst h
    rw [← hxy, dist_self]
    exact zero_mem_centerOfDistances _
  · rw [← hxy, discreteMetric_dist_of_ne h]
    refine mem_centerOfDistances_iff.mpr ⟨zero_le_one, fun p ↦ ?_⟩
    obtain ⟨q, hqp⟩ := exists_ne p
    exact ⟨q, discreteMetric_dist_of_ne hqp⟩

/-- The central graph of `Fin 3` with the discrete metric is isomorphic to `cycleGraph 3`. -/
theorem centralGraph_discreteMetric_fin_three_iso_cycleGraph :
    Nonempty (centralGraph (DiscreteMetric (Fin 3)) ≃g SimpleGraph.cycleGraph 3) := by
  rw [centralGraph_discreteMetric_eq_top, SimpleGraph.cycleGraph_three_eq_top]
  exact ⟨{ toEquiv := discreteMetricEquiv (Fin 3)
           map_rel_iff' := by simp [DiscreteMetric.ext_iff] }⟩

end OrderThreeGraphs

/-! ### 2. The Four-Point Metric Space and Minimal 4-Centrality -/

section Fig2MinimalFourCentral

/-- Explicit distance matrix on `Fin 4` with cycle edges `(3, 4, 3, 4)` and diagonals `5`. -/
def fig2Dist (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 3
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 4
  else 5

/-- Definitional expansion of `fig2Dist`. -/
lemma fig2Dist_def (i j : Fin 4) :
    fig2Dist i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 3
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 4
      else 5 := rfl

@[simp] lemma fig2Dist_self (i : Fin 4) : fig2Dist i i = 0 := by simp [fig2Dist]
@[simp] lemma fig2Dist_01 : fig2Dist 0 1 = 3 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_10 : fig2Dist 1 0 = 3 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_23 : fig2Dist 2 3 = 3 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_32 : fig2Dist 3 2 = 3 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_12 : fig2Dist 1 2 = 4 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_21 : fig2Dist 2 1 = 4 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_30 : fig2Dist 3 0 = 4 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_03 : fig2Dist 0 3 = 4 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_02 : fig2Dist 0 2 = 5 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_20 : fig2Dist 2 0 = 5 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_13 : fig2Dist 1 3 = 5 := by norm_num [fig2Dist]
@[simp] lemma fig2Dist_31 : fig2Dist 3 1 = 5 := by norm_num [fig2Dist]

/-- Symmetry of `fig2Dist`. -/
lemma fig2Dist_comm (i j : Fin 4) : fig2Dist i j = fig2Dist j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- Nonnegativity of `fig2Dist`. -/
lemma fig2Dist_nonneg (i j : Fin 4) : 0 ≤ fig2Dist i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Upper bound `fig2Dist i j ≤ 5`. -/
lemma fig2Dist_le_five (i j : Fin 4) : fig2Dist i j ≤ 5 := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Positive lower bound `3 ≤ fig2Dist i j` for distinct indices. -/
lemma three_le_fig2Dist_of_ne {i j : Fin 4} (h : i ≠ j) : 3 ≤ fig2Dist i j := by
  fin_cases i <;> fin_cases j <;> simp at h <;> norm_num

/-- Triangle inequality for `fig2Dist`. -/
lemma fig2Dist_triangle (i j k : Fin 4) : fig2Dist i k ≤ fig2Dist i j + fig2Dist j k := by
  by_cases hik : i = k
  · subst hik
    rw [fig2Dist_self]
    exact add_nonneg (fig2Dist_nonneg _ _) (fig2Dist_nonneg _ _)
  · by_cases hij : i = j
    · subst hij
      rw [fig2Dist_self, zero_add]
    · by_cases hjk : j = k
      · subst hjk
        rw [fig2Dist_self, add_zero]
      · have h1 := three_le_fig2Dist_of_ne hij
        have h2 := three_le_fig2Dist_of_ne hjk
        have h3 := fig2Dist_le_five i k
        linarith

/-- Separation property for `fig2Dist`. -/
lemma fig2Dist_eq_zero {i j : Fin 4} (h : fig2Dist i j = 0) : i = j := by
  by_contra hne
  have h3 := three_le_fig2Dist_of_ne hne
  linarith

/-- The four-point metric space with distances `3, 4, 3, 4` around a `4`-cycle and diagonals `5`
(isometric to the `3 × 4` rectangle in `ℝ²`). -/
@[ext]
structure Fig2Space where
  /-- Index in `Fin 4`. -/
  val : Fin 4

/-- Canonical bijection between `Fig2Space` and `Fin 4`. -/
def fig2SpaceEquivFin4 : Fig2Space ≃ Fin 4 where
  toFun := Fig2Space.val
  invFun := Fig2Space.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `fig2SpaceEquivFin4`. -/
@[simp]
lemma fig2SpaceEquivFin4_apply (x : Fig2Space) : fig2SpaceEquivFin4 x = x.val := rfl

/-- Evaluation of `fig2SpaceEquivFin4.symm`. -/
@[simp]
lemma fig2SpaceEquivFin4_symm_apply (i : Fin 4) : fig2SpaceEquivFin4.symm i = ⟨i⟩ := rfl

/-- Decidable equality on `Fig2Space`. -/
instance instDecidableEqFig2Space : DecidableEq Fig2Space :=
  fig2SpaceEquivFin4.decidableEq

/-- `Fintype` instance on `Fig2Space`. -/
instance instFintypeFig2Space : Fintype Fig2Space :=
  Fintype.ofEquiv (Fin 4) fig2SpaceEquivFin4.symm

/-- `Nonempty` instance on `Fig2Space`. -/
instance instNonemptyFig2Space : Nonempty Fig2Space := ⟨⟨0⟩⟩

/-- Metric space structure on `Fig2Space`. -/
instance instMetricSpaceFig2Space : MetricSpace Fig2Space :=
  @MetricSpace.ofDistTopology Fig2Space ⊥
    (fun x y ↦ fig2Dist x.val y.val)
    (fun x ↦ fig2Dist_self x.val)
    (fun x y ↦ fig2Dist_comm x.val y.val)
    (fun x y z ↦ fig2Dist_triangle x.val y.val z.val)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      have hxy : x.val = y.val := by
        by_contra hne
        have h3 := three_le_fig2Dist_of_ne hne
        linarith
      rwa [show y = x from Fig2Space.ext hxy.symm]⟩, fun _ ↦ trivial⟩)
    (fun x y h ↦ Fig2Space.ext (fig2Dist_eq_zero h))

/-- Definitional formula for distance in `Fig2Space`. -/
lemma fig2Space_dist_def (x y : Fig2Space) : dist x y = fig2Dist x.val y.val := rfl

/-- Evaluation of `dist` on `Fig2Space.mk`. -/
@[simp]
lemma fig2Space_dist_mk (i j : Fin 4) :
    dist (Fig2Space.mk i) (Fig2Space.mk j) = fig2Dist i j := rfl

/-- `Fig2Space` has cardinality `4`. -/
theorem card_fig2Space : Fintype.card Fig2Space = 4 := by
  rw [Fintype.card_congr fig2SpaceEquivFin4, Fintype.card_fin]

/-- The distance set of `Fig2Space` is `{0, 3, 4, 5}`. -/
theorem distanceSet_fig2Space : distanceSet Fig2Space = {0, 3, 4, 5} := by
  ext t
  rw [mem_distanceSet_iff]
  constructor
  · rintro ⟨⟨i⟩, ⟨j⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> simp
  · intro ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨⟨0⟩, ⟨0⟩, by simp⟩
    · exact ⟨⟨0⟩, ⟨1⟩, by simp⟩
    · exact ⟨⟨1⟩, ⟨2⟩, by simp⟩
    · exact ⟨⟨0⟩, ⟨2⟩, by simp⟩

/-- The center of distances of `Fig2Space` is `{0, 3, 4, 5}`. -/
theorem centerOfDistances_fig2Space : centerOfDistances Fig2Space = {0, 3, 4, 5} := by
  apply Set.Subset.antisymm
  · exact (centerOfDistances_subset_distanceSet Fig2Space).trans distanceSet_fig2Space.le
  · intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zero_mem_centerOfDistances Fig2Space
    · refine mem_centerOfDistances_iff.mpr ⟨by norm_num, fun ⟨p⟩ ↦ ?_⟩
      fin_cases p
      · exact ⟨⟨1⟩, by simp⟩
      · exact ⟨⟨0⟩, by simp⟩
      · exact ⟨⟨3⟩, by simp⟩
      · exact ⟨⟨2⟩, by simp⟩
    · refine mem_centerOfDistances_iff.mpr ⟨by norm_num, fun ⟨p⟩ ↦ ?_⟩
      fin_cases p
      · exact ⟨⟨3⟩, by simp⟩
      · exact ⟨⟨2⟩, by simp⟩
      · exact ⟨⟨1⟩, by simp⟩
      · exact ⟨⟨0⟩, by simp⟩
    · refine mem_centerOfDistances_iff.mpr ⟨by norm_num, fun ⟨p⟩ ↦ ?_⟩
      fin_cases p
      · exact ⟨⟨2⟩, by simp⟩
      · exact ⟨⟨3⟩, by simp⟩
      · exact ⟨⟨0⟩, by simp⟩
      · exact ⟨⟨1⟩, by simp⟩

/-- The central graph of `Fig2Space` is complete. -/
theorem centralGraph_fig2Space_eq_top : centralGraph Fig2Space = ⊤ := by
  rw [centralGraph_eq_top_iff, distanceSet_fig2Space, centerOfDistances_fig2Space]

/-- `Fig2Space` is `4`-central. -/
theorem isKCentral_fig2Space_four : IsKCentral Fig2Space 4 := by
  refine isKCentral_iff_ncard_eq.mpr ?_
  rw [centerOfDistances_fig2Space]
  have h0 : (0 : ℝ) ∉ ({3, 4, 5} : Set ℝ) := by norm_num
  have h3 : (3 : ℝ) ∉ ({4, 5} : Set ℝ) := by norm_num
  have h45 : (4 : ℝ) ≠ 5 := by norm_num
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h3, Set.ncard_pair h45]

/-- Every metric space with finite center of distances is nonempty. -/
theorem nonempty_of_finite_centerOfDistances {X : Type*} [MetricSpace X]
    (h : (centerOfDistances X).Finite) : Nonempty X := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hIci : Set.Ici (0 : ℝ) ⊆ centerOfDistances X := fun t ht ↦
    mem_centerOfDistances_iff.mpr ⟨ht, fun p ↦ False.elim (hne.false p)⟩
  have hinf : (Set.Ici (0 : ℝ)).Infinite :=
    Set.infinite_of_injective_forall_mem Nat.cast_injective fun n : ℕ ↦
      show (0 : ℝ) ≤ n from Nat.cast_nonneg n
  exact hinf (h.subset hIci)

/-- `Fig2Space` has minimum cardinality among all (finite or infinite) `4`-central metric spaces. -/
theorem enatCard_fig2Space_le_of_isKCentral_four (X : Type*) [MetricSpace X]
    (hX : IsKCentral X 4) : ENat.card Fig2Space ≤ ENat.card X := by
  have : Nonempty X := nonempty_of_finite_centerOfDistances (isKCentral_iff.mp hX).1
  rcases finite_or_infinite X with hfin | hinf
  · let := Fintype.ofFinite X
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Nat.cast_le, card_fig2Space]
    have h4 : 4 ≤ Fintype.card X := by
      rw [← (isKCentral_iff.mp hX).2]
      exact ncard_centerOfDistances_le_card X
    exact h4
  · rw [ENat.card_eq_top_of_infinite (α := X)]
    exact le_top

/-- Finite specialization: `Fig2Space` has minimum cardinality among finite `4`-central metric
spaces. -/
theorem card_fig2Space_le_of_isKCentral_four (X : Type*) [MetricSpace X] [Fintype X]
    (hX : IsKCentral X 4) : Fintype.card Fig2Space ≤ Fintype.card X := by
  have h := enatCard_fig2Space_le_of_isKCentral_four X hX
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Nat.cast_le] at h
  exact h

end Fig2MinimalFourCentral

/-! ### 3. Ultrametric Cardinality Bounds, Completeness, and Binary Hypercube Witness -/

section UltrametricBoundsAndWitness

private lemma centerOfDistances_eq_singleton_of_subsingleton (Y : Type*) [MetricSpace Y]
    [Subsingleton Y] [Nonempty Y] : centerOfDistances Y = {0} := by
  apply Set.Subset.antisymm _ (singleton_zero_subset_centerOfDistances Y)
  intro t ht
  obtain ⟨p⟩ := ‹Nonempty Y›
  obtain ⟨y, hy⟩ := exists_dist_eq_of_mem_centerOfDistances ht p
  rw [Subsingleton.elim y p, dist_self] at hy
  simp [← hy]

private lemma distanceSet_eq_singleton_of_subsingleton (Y : Type*) [MetricSpace Y]
    [Subsingleton Y] [Nonempty Y] : distanceSet Y = {0} := by
  ext t
  rw [mem_distanceSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, y, rfl⟩
    rw [Subsingleton.elim x y, dist_self]
  · rintro rfl
    obtain ⟨p⟩ := ‹Nonempty Y›
    exact ⟨p, p, dist_self p⟩

private lemma centerOfDistances_sdiff_diam_subset_ball {Y : Type*} [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] (hcard : 2 ≤ Fintype.card Y) (x : Y) :
    centerOfDistances Y \ {Metric.diam (Set.univ : Set Y)} ⊆
      centerOfDistances (Metric.ball x (Metric.diam (Set.univ : Set Y))) := by
  have : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  let δ := Metric.diam (Set.univ : Set Y)
  intro t ⟨htC, hne⟩
  have hle : t ≤ δ := by
    obtain ⟨a, b, hab⟩ := mem_distanceSet_iff.mp (centerOfDistances_subset_distanceSet Y htC)
    exact hab ▸ dist_le_diam_univ a b
  have hlt : t < δ := lt_of_le_of_ne hle hne
  refine mem_centerOfDistances_iff.mpr ⟨nonneg_of_mem_centerOfDistances htC, fun ⟨p, hp⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_dist_eq_of_mem_centerOfDistances htC p
  have hy_mem : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball] at hp ⊢
    exact (dist_triangle_max y p x).trans_lt (max_lt (hy.symm ▸ hlt) hp)
  refine ⟨⟨y, hy_mem⟩, ?_⟩
  simpa [Subtype.dist_eq] using hy

private lemma exists_disjoint_diam_ball {Y : Type*} [MetricSpace Y] [IsUltrametricDist Y]
    [Fintype Y] (hcard : 2 ≤ Fintype.card Y) (x : Y) :
    ∃ x' : Y, dist x' x = Metric.diam (Set.univ : Set Y) ∧
      Disjoint (Metric.ball x (Metric.diam (Set.univ : Set Y)))
        (Metric.ball x' (Metric.diam (Set.univ : Set Y))) := by
  let δ := Metric.diam (Set.univ : Set Y)
  have hδC : δ ∈ centerOfDistances Y := diam_univ_mem_centerOfDistances_of_two_le_card Y hcard
  obtain ⟨x', hx'⟩ := exists_dist_eq_of_mem_centerOfDistances hδC x
  refine ⟨x', hx', ?_⟩
  rcases IsUltrametricDist.ball_eq_or_disjoint x x' δ with heq | hdisj
  · exfalso
    have hpos : 0 < δ := diam_univ_pos_of_two_le_card Y hcard
    have hx'mem : x' ∈ Metric.ball x' δ := Metric.mem_ball_self hpos
    rw [← heq, Metric.mem_ball, hx'] at hx'mem
    exact lt_irrefl δ hx'mem
  · exact hdisj

private lemma dist_eq_diam_of_mem_disjoint_balls {Y : Type*} [MetricSpace Y] [IsUltrametricDist Y]
    [Finite Y] {x x' u v : Y} (hx' : dist x' x = Metric.diam (Set.univ : Set Y))
    (hu : u ∈ Metric.ball x (Metric.diam (Set.univ : Set Y)))
    (hv : v ∈ Metric.ball x' (Metric.diam (Set.univ : Set Y))) :
    dist u v = Metric.diam (Set.univ : Set Y) := by
  let δ := Metric.diam (Set.univ : Set Y)
  refine le_antisymm (dist_le_diam_univ u v) ?_
  by_contra hlt
  rw [not_le] at hlt
  rw [Metric.mem_ball] at hu hv
  have hvx : dist v x < δ := by
    refine (dist_triangle_max v u x).trans_lt (max_lt ?_ hu)
    rwa [dist_comm]
  have hx'x : dist x' x < δ :=
    (dist_triangle_max x' v x).trans_lt (max_lt (dist_comm v x' ▸ hv) hvx)
  exact hx'x.ne hx'

private lemma two_pow_ncard_centerOfDistances_sub_one_le_card_aux :
    ∀ n : ℕ, ∀ (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y] [Fintype Y] [Nonempty Y],
      Fintype.card Y ≤ n → 2 ^ ((centerOfDistances Y).ncard - 1) ≤ Fintype.card Y
  | 0, Y, _, _, _, _, hle => by
    have hpos : 0 < Fintype.card Y := Fintype.card_pos
    omega
  | n + 1, Y, _, _, _, _, hle => by
    classical
    by_cases hsmall : Fintype.card Y ≤ 1
    · have : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp hsmall
      rw [centerOfDistances_eq_singleton_of_subsingleton Y, Set.ncard_singleton]
      simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := Y))
    · have htwo : 2 ≤ Fintype.card Y := by omega
      let δ := Metric.diam (Set.univ : Set Y)
      obtain ⟨x₀⟩ := ‹Nonempty Y›
      obtain ⟨x₁, _, hdisj⟩ := exists_disjoint_diam_ball htwo x₀
      let B₀ : Set Y := Metric.ball x₀ δ
      let B₁ : Set Y := Metric.ball x₁ δ
      have hpos : 0 < δ := diam_univ_pos_of_two_le_card Y htwo
      have hB₀_ne : B₀.Nonempty := ⟨x₀, Metric.mem_ball_self hpos⟩
      have hB₁_ne : B₁.Nonempty := ⟨x₁, Metric.mem_ball_self hpos⟩
      have hsum : B₀.ncard + B₁.ncard ≤ Fintype.card Y := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite B₀) (Set.toFinite B₁)]
        have hsub : B₀ ∪ B₁ ⊆ Set.univ := Set.subset_univ _
        simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
      let S : Set Y := if B₀.ncard ≤ B₁.ncard then B₀ else B₁
      have hS_ball : ∃ z : Y, S = Metric.ball z δ := by
        dsimp only [S]
        split_ifs
        · exact ⟨x₀, rfl⟩
        · exact ⟨x₁, rfl⟩
      obtain ⟨z, hz⟩ := hS_ball
      have hS_ne : S.Nonempty := by
        dsimp only [S]
        split_ifs
        · exact hB₀_ne
        · exact hB₁_ne
      have h2S : 2 * S.ncard ≤ Fintype.card Y := by
        dsimp only [S]
        split_ifs with hcmp
        · omega
        · omega
      have : Nonempty S := hS_ne.to_subtype
      have hcardS : Fintype.card S = S.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hS_le : Fintype.card S ≤ n := by
        have hS_pos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS_ne
        omega
      have ih := two_pow_ncard_centerOfDistances_sub_one_le_card_aux n S hS_le
      have hsubC : centerOfDistances Y \ {δ} ⊆ centerOfDistances S := by
        rw [hz]
        exact centerOfDistances_sdiff_diam_subset_ball htwo z
      have hδC : δ ∈ centerOfDistances Y := diam_univ_mem_centerOfDistances_of_two_le_card Y htwo
      have hfinY : (centerOfDistances Y).Finite := finite_centerOfDistances Y
      have hfinS : (centerOfDistances S).Finite := finite_centerOfDistances S
      have hdiff : (centerOfDistances Y \ {δ}).ncard = (centerOfDistances Y).ncard - 1 := by
        have hadd := Set.ncard_sdiff_singleton_add_one hδC hfinY
        omega
      have hleC : (centerOfDistances Y).ncard - 1 ≤ (centerOfDistances S).ncard := by
        rw [← hdiff]
        exact Set.ncard_le_ncard hsubC hfinS
      have h1S : 1 ≤ (centerOfDistances S).ncard := one_le_ncard_centerOfDistances hfinS
      have hpow :
          2 ^ ((centerOfDistances Y).ncard - 1) ≤ 2 * 2 ^ ((centerOfDistances S).ncard - 1) := by
        have hexp :
            (centerOfDistances Y).ncard - 1 ≤ ((centerOfDistances S).ncard - 1) + 1 := by
          omega
        calc
          2 ^ ((centerOfDistances Y).ncard - 1)
              ≤ 2 ^ (((centerOfDistances S).ncard - 1) + 1) := Nat.pow_le_pow_right (by omega) hexp
          _ = 2 * 2 ^ ((centerOfDistances S).ncard - 1) := by ring
      calc
        2 ^ ((centerOfDistances Y).ncard - 1)
            ≤ 2 * 2 ^ ((centerOfDistances S).ncard - 1) := hpow
        _ ≤ 2 * Fintype.card S := Nat.mul_le_mul_left 2 ih
        _ ≤ Fintype.card Y := by simpa [hcardS] using h2S

/-- Every nonempty finite ultrametric space `Y` satisfies
`2 ^ ((centerOfDistances Y).ncard - 1) ≤ Fintype.card Y`. -/
theorem two_pow_ncard_centerOfDistances_sub_one_le_card (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] [Nonempty Y] :
    2 ^ ((centerOfDistances Y).ncard - 1) ≤ Fintype.card Y :=
  two_pow_ncard_centerOfDistances_sub_one_le_card_aux (Fintype.card Y) Y le_rfl

/-- Every finite `k`-central ultrametric space has at least `2 ^ (k - 1)` points. -/
theorem two_pow_sub_one_le_card_of_isKCentral_ultrametric (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] {k : ℕ} (hk : IsKCentral Y k) :
    2 ^ (k - 1) ≤ Fintype.card Y := by
  have : Nonempty Y := nonempty_of_finite_centerOfDistances (isKCentral_iff.mp hk).1
  rw [← (isKCentral_iff.mp hk).2]
  exact two_pow_ncard_centerOfDistances_sub_one_le_card Y

/-- Every (finite or infinite) `k`-central ultrametric space has extended cardinality at least
`2 ^ (k - 1)`. -/
theorem enatCard_two_pow_sub_one_le_of_isKCentral_ultrametric (X : Type*) [MetricSpace X]
    [IsUltrametricDist X] {k : ℕ} (hk : IsKCentral X k) :
    ((2 ^ (k - 1) : ℕ) : ℕ∞) ≤ ENat.card X := by
  rcases finite_or_infinite X with hfin | hinf
  · let := Fintype.ofFinite X
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le]
    exact two_pow_sub_one_le_card_of_isKCentral_ultrametric X hk
  · rw [ENat.card_eq_top_of_infinite]
    exact le_top

private lemma distanceSet_eq_centerOfDistances_of_card_eq_two_pow_aux :
    ∀ n : ℕ, ∀ (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y] [Fintype Y] [Nonempty Y],
      Fintype.card Y ≤ n →
      Fintype.card Y = 2 ^ ((centerOfDistances Y).ncard - 1) →
      distanceSet Y = centerOfDistances Y
  | 0, Y, _, _, _, _, hle, _ => by
    have hpos : 0 < Fintype.card Y := Fintype.card_pos
    omega
  | n + 1, Y, _, _, _, _, hle, hcard => by
    classical
    by_cases hsmall : Fintype.card Y ≤ 1
    · have : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp hsmall
      rw [distanceSet_eq_singleton_of_subsingleton Y,
        centerOfDistances_eq_singleton_of_subsingleton Y]
    · have htwo : 2 ≤ Fintype.card Y := by omega
      let δ := Metric.diam (Set.univ : Set Y)
      have hpos : 0 < δ := diam_univ_pos_of_two_le_card Y htwo
      have hδC : δ ∈ centerOfDistances Y := diam_univ_mem_centerOfDistances_of_two_le_card Y htwo
      have h0C : (0 : ℝ) ∈ centerOfDistances Y := zero_mem_centerOfDistances Y
      have hfinY : (centerOfDistances Y).Finite := finite_centerOfDistances Y
      have h2C : 2 ≤ (centerOfDistances Y).ncard := by
        have hsub : ({0, δ} : Set ℝ) ⊆ centerOfDistances Y := by
          intro t ht
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl <;> assumption
        have hpair : ({0, δ} : Set ℝ).ncard = 2 := Set.ncard_pair hpos.ne
        simpa [hpair] using Set.ncard_le_ncard hsub hfinY
      let m := 2 ^ ((centerOfDistances Y).ncard - 2)
      have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
      have hcard_eq : Fintype.card Y = 2 * m := by
        have hexp : (centerOfDistances Y).ncard - 1 = ((centerOfDistances Y).ncard - 2) + 1 := by
          omega
        rw [hcard, hexp]
        dsimp only [m]
        ring
      obtain ⟨x₀⟩ := ‹Nonempty Y›
      obtain ⟨x₁, hx₁, hdisj⟩ := exists_disjoint_diam_ball htwo x₀
      let B₀ : Set Y := Metric.ball x₀ δ
      let B₁ : Set Y := Metric.ball x₁ δ
      have hB₀_ne : B₀.Nonempty := ⟨x₀, Metric.mem_ball_self hpos⟩
      have hB₁_ne : B₁.Nonempty := ⟨x₁, Metric.mem_ball_self hpos⟩
      have : Nonempty B₀ := hB₀_ne.to_subtype
      have : Nonempty B₁ := hB₁_ne.to_subtype
      have hdiff : (centerOfDistances Y \ {δ}).ncard = (centerOfDistances Y).ncard - 1 := by
        have hadd := Set.ncard_sdiff_singleton_add_one hδC hfinY
        omega
      have hsub₀ : centerOfDistances Y \ {δ} ⊆ centerOfDistances B₀ :=
        centerOfDistances_sdiff_diam_subset_ball htwo x₀
      have hsub₁ : centerOfDistances Y \ {δ} ⊆ centerOfDistances B₁ :=
        centerOfDistances_sdiff_diam_subset_ball htwo x₁
      have hfin₀ : (centerOfDistances B₀).Finite := finite_centerOfDistances B₀
      have hfin₁ : (centerOfDistances B₁).Finite := finite_centerOfDistances B₁
      have hleC₀ : (centerOfDistances Y).ncard - 1 ≤ (centerOfDistances B₀).ncard := by
        rw [← hdiff]
        exact Set.ncard_le_ncard hsub₀ hfin₀
      have hleC₁ : (centerOfDistances Y).ncard - 1 ≤ (centerOfDistances B₁).ncard := by
        rw [← hdiff]
        exact Set.ncard_le_ncard hsub₁ hfin₁
      have hm_le₀ : m ≤ Fintype.card B₀ := by
        have hexp : (centerOfDistances Y).ncard - 2 ≤ (centerOfDistances B₀).ncard - 1 := by omega
        calc
          m ≤ 2 ^ ((centerOfDistances B₀).ncard - 1) := Nat.pow_le_pow_right (by omega) hexp
          _ ≤ Fintype.card B₀ := two_pow_ncard_centerOfDistances_sub_one_le_card B₀
      have hm_le₁ : m ≤ Fintype.card B₁ := by
        have hexp : (centerOfDistances Y).ncard - 2 ≤ (centerOfDistances B₁).ncard - 1 := by omega
        calc
          m ≤ 2 ^ ((centerOfDistances B₁).ncard - 1) := Nat.pow_le_pow_right (by omega) hexp
          _ ≤ Fintype.card B₁ := two_pow_ncard_centerOfDistances_sub_one_le_card B₁
      have hcard₀ : Fintype.card B₀ = B₀.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hcard₁ : Fintype.card B₁ = B₁.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hunion_le : Fintype.card B₀ + Fintype.card B₁ ≤ Fintype.card Y := by
        rw [hcard₀, hcard₁]
        change (Metric.ball x₀ δ).ncard + (Metric.ball x₁ δ).ncard ≤ Fintype.card Y
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        simpa using Set.ncard_le_ncard (Set.subset_univ (Metric.ball x₀ δ ∪ Metric.ball x₁ δ))
          (Set.toFinite (Set.univ : Set Y))
      have hB₀_eq : Fintype.card B₀ = m := by omega
      have hB₁_eq : Fintype.card B₁ = m := by omega
      have hunion_eq : B₀ ∪ B₁ = Set.univ := by
        refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
        rw [Set.ncard_union_eq hdisj (Set.toFinite B₀) (Set.toFinite B₁)]
        simp only [Set.ncard_univ, Nat.card_eq_fintype_card]
        change B₀.ncard + B₁.ncard ≥ Fintype.card Y
        rw [← hcard₀, ← hcard₁]
        omega
      have hpow₀_eq : Fintype.card B₀ = 2 ^ ((centerOfDistances B₀).ncard - 1) := by
        have h1 : m ≤ 2 ^ ((centerOfDistances B₀).ncard - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ ((centerOfDistances B₀).ncard - 1) ≤ Fintype.card B₀ :=
          two_pow_ncard_centerOfDistances_sub_one_le_card B₀
        omega
      have hpow₁_eq : Fintype.card B₁ = 2 ^ ((centerOfDistances B₁).ncard - 1) := by
        have h1 : m ≤ 2 ^ ((centerOfDistances B₁).ncard - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ ((centerOfDistances B₁).ncard - 1) ≤ Fintype.card B₁ :=
          two_pow_ncard_centerOfDistances_sub_one_le_card B₁
        omega
      have hc₀ : (centerOfDistances B₀).ncard = (centerOfDistances Y).ncard - 1 := by
        have hpow_eq :
            2 ^ ((centerOfDistances B₀).ncard - 1) = 2 ^ ((centerOfDistances Y).ncard - 2) := by
          rw [← hpow₀_eq, hB₀_eq]
        have hinj := Nat.pow_right_injective (by norm_num : 1 < 2) hpow_eq
        have h10 : 1 ≤ (centerOfDistances B₀).ncard := one_le_ncard_centerOfDistances hfin₀
        omega
      have hc₁ : (centerOfDistances B₁).ncard = (centerOfDistances Y).ncard - 1 := by
        have hpow_eq :
            2 ^ ((centerOfDistances B₁).ncard - 1) = 2 ^ ((centerOfDistances Y).ncard - 2) := by
          rw [← hpow₁_eq, hB₁_eq]
        have hinj := Nat.pow_right_injective (by norm_num : 1 < 2) hpow_eq
        have h11 : 1 ≤ (centerOfDistances B₁).ncard := one_le_ncard_centerOfDistances hfin₁
        omega
      have hCB₀ : centerOfDistances B₀ = centerOfDistances Y \ {δ} :=
        (Set.eq_of_subset_of_ncard_le hsub₀ (by rw [hdiff, hc₀]) hfin₀).symm
      have hCB₁ : centerOfDistances B₁ = centerOfDistances Y \ {δ} :=
        (Set.eq_of_subset_of_ncard_le hsub₁ (by rw [hdiff, hc₁]) hfin₁).symm
      have ih₀ : distanceSet B₀ = centerOfDistances B₀ :=
        distanceSet_eq_centerOfDistances_of_card_eq_two_pow_aux n B₀ (by omega) hpow₀_eq
      have ih₁ : distanceSet B₁ = centerOfDistances B₁ :=
        distanceSet_eq_centerOfDistances_of_card_eq_two_pow_aux n B₁ (by omega) hpow₁_eq
      apply Set.Subset.antisymm _ (centerOfDistances_subset_distanceSet Y)
      intro t ht
      obtain ⟨u, v, rfl⟩ := mem_distanceSet_iff.mp ht
      have hu_mem : u ∈ B₀ ∪ B₁ := hunion_eq ▸ Set.mem_univ u
      have hv_mem : v ∈ B₀ ∪ B₁ := hunion_eq ▸ Set.mem_univ v
      rcases hu_mem with hu₀ | hu₁ <;> rcases hv_mem with hv₀ | hv₁
      · have hmem : dist (⟨u, hu₀⟩ : B₀) ⟨v, hv₀⟩ ∈ distanceSet B₀ := dist_mem_distanceSet _ _
        rw [ih₀, hCB₀] at hmem
        exact hmem.1
      · rw [dist_eq_diam_of_mem_disjoint_balls hx₁ hu₀ hv₁]
        exact hδC
      · rw [dist_comm, dist_eq_diam_of_mem_disjoint_balls hx₁ hv₀ hu₁]
        exact hδC
      · have hmem : dist (⟨u, hu₁⟩ : B₁) ⟨v, hv₁⟩ ∈ distanceSet B₁ := dist_mem_distanceSet _ _
        rw [ih₁, hCB₁] at hmem
        exact hmem.1

/-- If a nonempty finite ultrametric space `Y` achieves the cardinality lower bound
`Fintype.card Y = 2 ^ ((centerOfDistances Y).ncard - 1)`, then
`distanceSet Y = centerOfDistances Y`. -/
theorem distanceSet_eq_centerOfDistances_of_card_eq_two_pow (Y : Type*) [MetricSpace Y]
    [IsUltrametricDist Y] [Fintype Y] [Nonempty Y]
    (hcard : Fintype.card Y = 2 ^ ((centerOfDistances Y).ncard - 1)) :
    distanceSet Y = centerOfDistances Y :=
  distanceSet_eq_centerOfDistances_of_card_eq_two_pow_aux (Fintype.card Y) Y le_rfl hcard

/-- If a nonempty finite ultrametric space `Y` satisfies
`Fintype.card Y = 2 ^ ((centerOfDistances Y).ncard - 1)`, then its central graph is complete. -/
theorem centralGraph_eq_top_of_card_eq_two_pow (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y]
    [Fintype Y] [Nonempty Y]
    (hcard : Fintype.card Y = 2 ^ ((centerOfDistances Y).ncard - 1)) :
    centralGraph Y = ⊤ :=
  (centralGraph_eq_top_iff Y).mpr (distanceSet_eq_centerOfDistances_of_card_eq_two_pow Y hcard)

/-- If a nonempty finite ultrametric space `Y` satisfies
`Fintype.card Y = 2 ^ ((centerOfDistances Y).ncard - 1)`, then
`(distanceSet Y).ncard = (centerOfDistances Y).ncard`. -/
theorem ncard_distanceSet_eq_of_card_eq_two_pow (Y : Type*) [MetricSpace Y] [IsUltrametricDist Y]
    [Fintype Y] [Nonempty Y]
    (hcard : Fintype.card Y = 2 ^ ((centerOfDistances Y).ncard - 1)) :
    (distanceSet Y).ncard = (centerOfDistances Y).ncard :=
  congrArg Set.ncard (distanceSet_eq_centerOfDistances_of_card_eq_two_pow Y hcard)

/-- Inductive `2 ^ m`-point ultrametric cube realizing `m + 1` central distances. -/
inductive BinaryCubeUltrametric : ℕ → Type
  | zero : BinaryCubeUltrametric 0
  | inl {m : ℕ} : BinaryCubeUltrametric m → BinaryCubeUltrametric (m + 1)
  | inr {m : ℕ} : BinaryCubeUltrametric m → BinaryCubeUltrametric (m + 1)
  deriving DecidableEq

/-- Equivalence between `BinaryCubeUltrametric 0` and `Unit`. -/
def binaryCubeZeroEquiv : BinaryCubeUltrametric 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .zero
  left_inv | .zero => rfl
  right_inv | () => rfl

/-- Evaluation of `binaryCubeZeroEquiv`. -/
@[simp]
lemma binaryCubeZeroEquiv_apply (x : BinaryCubeUltrametric 0) :
    binaryCubeZeroEquiv x = () := rfl

/-- Evaluation of `binaryCubeZeroEquiv.symm`. -/
@[simp]
lemma binaryCubeZeroEquiv_symm_apply (u : Unit) :
    binaryCubeZeroEquiv.symm u = .zero := rfl

/-- Equivalence between `BinaryCubeUltrametric (m + 1)` and two copies of
`BinaryCubeUltrametric m`. -/
def binaryCubeSuccEquiv (m : ℕ) :
    BinaryCubeUltrametric (m + 1) ≃ BinaryCubeUltrametric m ⊕ BinaryCubeUltrametric m where
  toFun
    | .inl x => .inl x
    | .inr x => .inr x
  invFun
    | .inl x => .inl x
    | .inr x => .inr x
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- Evaluation of `binaryCubeSuccEquiv` on `.inl`. -/
@[simp]
lemma binaryCubeSuccEquiv_apply_inl {m : ℕ} (x : BinaryCubeUltrametric m) :
    binaryCubeSuccEquiv m (.inl x) = .inl x := rfl

/-- Evaluation of `binaryCubeSuccEquiv` on `.inr`. -/
@[simp]
lemma binaryCubeSuccEquiv_apply_inr {m : ℕ} (x : BinaryCubeUltrametric m) :
    binaryCubeSuccEquiv m (.inr x) = .inr x := rfl

/-- Evaluation of `(binaryCubeSuccEquiv m).symm` on `.inl`. -/
@[simp]
lemma binaryCubeSuccEquiv_symm_apply_inl {m : ℕ} (x : BinaryCubeUltrametric m) :
    (binaryCubeSuccEquiv m).symm (.inl x) = .inl x := rfl

/-- Evaluation of `(binaryCubeSuccEquiv m).symm` on `.inr`. -/
@[simp]
lemma binaryCubeSuccEquiv_symm_apply_inr {m : ℕ} (x : BinaryCubeUltrametric m) :
    (binaryCubeSuccEquiv m).symm (.inr x) = .inr x := rfl

/-- `Fintype` instance on `BinaryCubeUltrametric m`. -/
instance instFintypeBinaryCubeUltrametric : ∀ m : ℕ, Fintype (BinaryCubeUltrametric m)
  | 0 => Fintype.ofEquiv Unit binaryCubeZeroEquiv.symm
  | m + 1 =>
    let _ := instFintypeBinaryCubeUltrametric m
    Fintype.ofEquiv (BinaryCubeUltrametric m ⊕ BinaryCubeUltrametric m)
      (binaryCubeSuccEquiv m).symm

/-- `Nonempty` instance on `BinaryCubeUltrametric m`. -/
instance instNonemptyBinaryCubeUltrametric : ∀ m : ℕ, Nonempty (BinaryCubeUltrametric m)
  | 0 => ⟨.zero⟩
  | m + 1 =>
    let ⟨x⟩ := instNonemptyBinaryCubeUltrametric m
    ⟨.inl x⟩

/-- Pairwise ultrametric distance on `BinaryCubeUltrametric m`. -/
def binaryCubeDist : {m : ℕ} → BinaryCubeUltrametric m → BinaryCubeUltrametric m → ℝ
  | 0, .zero, .zero => 0
  | _ + 1, .inl x, .inl y => binaryCubeDist x y
  | _ + 1, .inr x, .inr y => binaryCubeDist x y
  | m + 1, .inl _, .inr _ => (m : ℝ) + 1
  | m + 1, .inr _, .inl _ => (m : ℝ) + 1

/-- Self-distance vanishes for `binaryCubeDist`. -/
lemma binaryCubeDist_self : ∀ {m : ℕ} (x : BinaryCubeUltrametric m), binaryCubeDist x x = 0
  | 0, .zero => rfl
  | _ + 1, .inl x => binaryCubeDist_self x
  | _ + 1, .inr x => binaryCubeDist_self x

/-- Symmetry of `binaryCubeDist`. -/
lemma binaryCubeDist_comm :
    ∀ {m : ℕ} (x y : BinaryCubeUltrametric m), binaryCubeDist x y = binaryCubeDist y x
  | 0, .zero, .zero => rfl
  | _ + 1, .inl x, .inl y => binaryCubeDist_comm x y
  | _ + 1, .inr x, .inr y => binaryCubeDist_comm x y
  | _ + 1, .inl _, .inr _ => rfl
  | _ + 1, .inr _, .inl _ => rfl

/-- Nonnegativity of `binaryCubeDist`. -/
lemma binaryCubeDist_nonneg :
    ∀ {m : ℕ} (x y : BinaryCubeUltrametric m), 0 ≤ binaryCubeDist x y
  | 0, .zero, .zero => le_rfl
  | _ + 1, .inl x, .inl y => binaryCubeDist_nonneg x y
  | _ + 1, .inr x, .inr y => binaryCubeDist_nonneg x y
  | m + 1, .inl _, .inr _ => by simp only [binaryCubeDist]; linarith [Nat.cast_nonneg (α := ℝ) m]
  | m + 1, .inr _, .inl _ => by simp only [binaryCubeDist]; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Diameter upper bound `binaryCubeDist x y ≤ m` on `BinaryCubeUltrametric m`. -/
lemma binaryCubeDist_le :
    ∀ {m : ℕ} (x y : BinaryCubeUltrametric m), binaryCubeDist x y ≤ (m : ℝ)
  | 0, .zero, .zero => by simp [binaryCubeDist]
  | m + 1, .inl x, .inl y => (binaryCubeDist_le x y).trans (by push_cast; linarith)
  | m + 1, .inr x, .inr y => (binaryCubeDist_le x y).trans (by push_cast; linarith)
  | _ + 1, .inl _, .inr _ => by simp [binaryCubeDist]
  | _ + 1, .inr _, .inl _ => by simp [binaryCubeDist]

/-- Ultrametric triangle inequality for `binaryCubeDist`. -/
lemma binaryCubeDist_triangle_max :
    ∀ {m : ℕ} (x y z : BinaryCubeUltrametric m),
      binaryCubeDist x z ≤ max (binaryCubeDist x y) (binaryCubeDist y z)
  | 0, .zero, .zero, .zero => by simp [binaryCubeDist]
  | m + 1, .inl x, .inl y, .inl z => binaryCubeDist_triangle_max x y z
  | m + 1, .inr x, .inr y, .inr z => binaryCubeDist_triangle_max x y z
  | _ + 1, .inl _, .inl _, .inr _ => by simp [binaryCubeDist]
  | m + 1, .inl x, .inr _, .inl z =>
    (binaryCubeDist_le x z).trans (by
      simp only [binaryCubeDist, le_max_iff]
      left
      linarith)
  | _ + 1, .inl _, .inr _, .inr _ => by simp [binaryCubeDist]
  | _ + 1, .inr _, .inl _, .inl _ => by simp [binaryCubeDist]
  | m + 1, .inr x, .inl _, .inr z =>
    (binaryCubeDist_le x z).trans (by
      simp only [binaryCubeDist, le_max_iff]
      left
      linarith)
  | _ + 1, .inr _, .inr _, .inl _ => by simp [binaryCubeDist]

/-- Distinct points in `BinaryCubeUltrametric m` have distance at least `1`. -/
lemma binaryCubeDist_ge_one_of_ne :
    ∀ {m : ℕ} {x y : BinaryCubeUltrametric m}, x ≠ y → 1 ≤ binaryCubeDist x y
  | 0, .zero, .zero, h => False.elim (h rfl)
  | m + 1, .inl x, .inl y, h =>
    @binaryCubeDist_ge_one_of_ne m x y (fun hxy ↦ h (congrArg BinaryCubeUltrametric.inl hxy))
  | m + 1, .inr x, .inr y, h =>
    @binaryCubeDist_ge_one_of_ne m x y (fun hxy ↦ h (congrArg BinaryCubeUltrametric.inr hxy))
  | _ + 1, .inl _, .inr _, _ => by simp [binaryCubeDist]
  | _ + 1, .inr _, .inl _, _ => by simp [binaryCubeDist]

/-- Metric space structure on `BinaryCubeUltrametric m`. -/
instance instMetricSpaceBinaryCubeUltrametric (m : ℕ) :
    MetricSpace (BinaryCubeUltrametric m) :=
  @MetricSpace.ofDistTopology (BinaryCubeUltrametric m) ⊥
    binaryCubeDist
    binaryCubeDist_self
    binaryCubeDist_comm
    (fun x y z ↦ (binaryCubeDist_triangle_max x y z).trans
      (max_le (le_add_of_nonneg_right (binaryCubeDist_nonneg y z))
        (le_add_of_nonneg_left (binaryCubeDist_nonneg x y))))
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      by_cases hxy : x = y
      · rwa [← hxy]
      · exact False.elim ((not_le_of_gt hy) (binaryCubeDist_ge_one_of_ne hxy))⟩,
      fun _ ↦ trivial⟩)
    (fun x y h ↦ by
      by_contra hne
      have h1 := binaryCubeDist_ge_one_of_ne hne
      linarith)

/-- `BinaryCubeUltrametric m` satisfies the ultrametric inequality. -/
instance instIsUltrametricDistBinaryCubeUltrametric (m : ℕ) :
    IsUltrametricDist (BinaryCubeUltrametric m) where
  dist_triangle_max := binaryCubeDist_triangle_max

/-- Definitional formula for `dist` in `BinaryCubeUltrametric m`. -/
lemma binaryCubeUltrametric_dist_def {m : ℕ} (x y : BinaryCubeUltrametric m) :
    dist x y = binaryCubeDist x y := rfl

/-- Distance within the left half of `BinaryCubeUltrametric (m + 1)`. -/
@[simp]
lemma dist_binaryCubeUltrametric_inl_inl {m : ℕ} (x y : BinaryCubeUltrametric m) :
    dist (BinaryCubeUltrametric.inl x) (BinaryCubeUltrametric.inl y) = dist x y := rfl

/-- Distance within the right half of `BinaryCubeUltrametric (m + 1)`. -/
@[simp]
lemma dist_binaryCubeUltrametric_inr_inr {m : ℕ} (x y : BinaryCubeUltrametric m) :
    dist (BinaryCubeUltrametric.inr x) (BinaryCubeUltrametric.inr y) = dist x y := rfl

/-- Cross-half distance from `.inl` to `.inr` in `BinaryCubeUltrametric (m + 1)`. -/
@[simp]
lemma dist_binaryCubeUltrametric_inl_inr {m : ℕ} (x y : BinaryCubeUltrametric m) :
    dist (BinaryCubeUltrametric.inl x) (BinaryCubeUltrametric.inr y) = (m : ℝ) + 1 := rfl

/-- Cross-half distance from `.inr` to `.inl` in `BinaryCubeUltrametric (m + 1)`. -/
@[simp]
lemma dist_binaryCubeUltrametric_inr_inl {m : ℕ} (x y : BinaryCubeUltrametric m) :
    dist (BinaryCubeUltrametric.inr x) (BinaryCubeUltrametric.inl y) = (m : ℝ) + 1 := rfl

/-- `BinaryCubeUltrametric m` has cardinality `2 ^ m`. -/
theorem card_binaryCubeUltrametric : ∀ m : ℕ, Fintype.card (BinaryCubeUltrametric m) = 2 ^ m
  | 0 => by
    rw [Fintype.card_congr binaryCubeZeroEquiv, Fintype.card_unique, pow_zero]
  | m + 1 => by
    rw [Fintype.card_congr (binaryCubeSuccEquiv m), Fintype.card_sum,
      card_binaryCubeUltrametric m]
    ring

private lemma exists_dist_nat_binaryCube :
    ∀ {m : ℕ} (p : BinaryCubeUltrametric m) {k : ℕ}, k ≤ m →
      ∃ y : BinaryCubeUltrametric m, dist y p = (k : ℝ)
  | 0, .zero, k, hk => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨.zero, by simp [dist_self]⟩
  | m + 1, .inl x, k, hk => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨y, hy⟩ := exists_dist_nat_binaryCube x (Nat.lt_succ_iff.mp hlt)
      exact ⟨.inl y, by simpa using hy⟩
    · exact ⟨.inr x, by simp⟩
  | m + 1, .inr x, k, hk => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨y, hy⟩ := exists_dist_nat_binaryCube x (Nat.lt_succ_iff.mp hlt)
      exact ⟨.inr y, by simpa using hy⟩
    · exact ⟨.inl x, by simp⟩

private lemma dist_mem_Iic_binaryCube :
    ∀ {m : ℕ} (x y : BinaryCubeUltrametric m), dist x y ∈ (Nat.cast '' Set.Iic m : Set ℝ)
  | 0, .zero, .zero => ⟨0, Set.mem_Iic.mpr (Nat.zero_le 0), by simp [dist_self]⟩
  | m + 1, .inl x, .inl y => by
    obtain ⟨k, hk, hkx⟩ := dist_mem_Iic_binaryCube x y
    exact ⟨k, Set.mem_Iic.mpr ((Set.mem_Iic.mp hk).trans (Nat.le_succ m)), by simpa using hkx⟩
  | m + 1, .inr x, .inr y => by
    obtain ⟨k, hk, hkx⟩ := dist_mem_Iic_binaryCube x y
    exact ⟨k, Set.mem_Iic.mpr ((Set.mem_Iic.mp hk).trans (Nat.le_succ m)), by simpa using hkx⟩
  | m + 1, .inl _, .inr _ => ⟨m + 1, Set.mem_Iic.mpr le_rfl, by simp⟩
  | m + 1, .inr _, .inl _ => ⟨m + 1, Set.mem_Iic.mpr le_rfl, by simp⟩

/-- The distance set of `BinaryCubeUltrametric m` is `{0, 1, ..., m}`. -/
theorem distanceSet_binaryCubeUltrametric (m : ℕ) :
    distanceSet (BinaryCubeUltrametric m) = Nat.cast '' Set.Iic m := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨x, y, rfl⟩ := mem_distanceSet_iff.mp ht
    exact dist_mem_Iic_binaryCube x y
  · rintro t ⟨k, hk, rfl⟩
    obtain ⟨p⟩ := instNonemptyBinaryCubeUltrametric m
    obtain ⟨y, hy⟩ := exists_dist_nat_binaryCube p hk
    exact mem_distanceSet_iff.mpr ⟨y, p, hy⟩

/-- The center of distances of `BinaryCubeUltrametric m` is `{0, 1, ..., m}`. -/
theorem centerOfDistances_binaryCubeUltrametric (m : ℕ) :
    centerOfDistances (BinaryCubeUltrametric m) = Nat.cast '' Set.Iic m := by
  apply Set.Subset.antisymm
  · exact (centerOfDistances_subset_distanceSet _).trans (distanceSet_binaryCubeUltrametric m).le
  · rintro t ⟨k, hk, rfl⟩
    refine mem_centerOfDistances_iff.mpr ⟨Nat.cast_nonneg k, fun p ↦ ?_⟩
    exact exists_dist_nat_binaryCube p hk

/-- The center of distances of `BinaryCubeUltrametric m` has cardinality `m + 1`. -/
theorem ncard_centerOfDistances_binaryCubeUltrametric (m : ℕ) :
    (centerOfDistances (BinaryCubeUltrametric m)).ncard = m + 1 := by
  rw [centerOfDistances_binaryCubeUltrametric m,
    Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Iic,
    Set.ncard_coe_finset, Nat.card_Iic]

/-- `BinaryCubeUltrametric m` is `(m + 1)`-central. -/
theorem isKCentral_binaryCubeUltrametric (m : ℕ) :
    IsKCentral (BinaryCubeUltrametric m) (m + 1) :=
  isKCentral_iff_ncard_eq.mpr (ncard_centerOfDistances_binaryCubeUltrametric m)

/-- `BinaryCubeUltrametric m` attains equality in the ultrametric cardinality lower bound. -/
theorem card_binaryCubeUltrametric_eq_two_pow (m : ℕ) :
    Fintype.card (BinaryCubeUltrametric m) =
      2 ^ ((centerOfDistances (BinaryCubeUltrametric m)).ncard - 1) := by
  rw [card_binaryCubeUltrametric, ncard_centerOfDistances_binaryCubeUltrametric]
  simp

/-- The central graph of `BinaryCubeUltrametric m` is complete. -/
theorem centralGraph_binaryCubeUltrametric_eq_top (m : ℕ) :
    centralGraph (BinaryCubeUltrametric m) = ⊤ :=
  centralGraph_eq_top_of_card_eq_two_pow _ (card_binaryCubeUltrametric_eq_two_pow m)

end UltrametricBoundsAndWitness

end Papers.arxiv_2610_11596
