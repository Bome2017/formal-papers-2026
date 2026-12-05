module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.MasterProblem
public import Papers.arxiv_2607_15837.BidirectionalLabeling

import Mathlib.Tactic.Linarith

/-!
# Branch-and-Price: Edge Branching, Ryan–Foster Branching, and Symmetry Breaking

Formalizes the edge-branching, Ryan–Foster branching, and symmetry-breaking strategies from
Section 6 (`\label{sec:bnp}`, `main.tex:756–783, 799–810`) of Mohammed Ghannam, Ambros Gleixner,
Gioni Mexi, and Edward Lam, *"A Numerically-safe Branch-Price-and-Cut Algorithm for the
Length-Constrained Cycle Partition Problem"*, `arXiv:2607.15837v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Pricing-side Ryan–Foster label resources and the two
associated formalization repairs (`main.tex:784–791`) live in
`Papers.arxiv_2607_15837.RyanFosterPricing`.

## Main declarations

- **Edge branching**: `Papers.arxiv_2607_15837.edgeUsage`, `rmpEdgeUsage`,
  `edgeUsage_extendColumns`, `edgeUsage_cyclePartitionIndicator`, `EdgeBranchState`,
  `RespectsEdgeBranch`, `edgeBranch_partition_binary`, `edgeBranch_deleted_extension_sound`,
  `edgeBranch_fixed_extension_forced`.
- **Ryan–Foster branching**: `Papers.arxiv_2607_15837.pairUsage`,
  `pairUsage_cyclePartitionIndicator`, `RFBranchState`, `RespectsRFBranch`,
  `rfBranch_partition_binary`, `exists_fractional_pair_of_distinct_nodes`,
  `exists_distinct_nodes_mp_sol_same_obj`.
- **Symmetry breaking**: `CritLt`, `CritLe`, `canonicalStart`, `symmetryBreaking_partition`,
  `skip_pricing_of_fixed_edge`, `skip_pricing_of_rf_must`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`, lines 756–783,
799–810):
- Edge Branching (lines 759–770): `edgeUsage`, `rmpEdgeUsage`, `EdgeBranchState`,
  `RespectsEdgeBranch`, `edgeBranch_partition_binary`, `edgeBranch_deleted_extension_sound`,
  `edgeBranch_fixed_extension_forced`.
- Ryan–Foster Branching (lines 772–783): `pairUsage`, `RFBranchState`, `RespectsRFBranch`,
  `rfBranch_partition_binary`, `exists_fractional_pair_of_distinct_nodes`,
  `exists_distinct_nodes_mp_sol_same_obj`.
- Symmetry Breaking (lines 799–810): `CritLt`, `CritLe`, `canonicalStart`,
  `symmetryBreaking_partition`, `skip_pricing_of_fixed_edge`, `skip_pricing_of_rf_must`.
-/

public section

namespace Papers.arxiv_2607_15837

open scoped Matrix

/-! ### 1. Edge Branching (`main.tex:759–770`) -/

section EdgeBranching
variable {V : Type*}

/-- Implicit edge variable $x_e = \sum_{C \in \Omega : e \in E(C)} \lambda_C$ on `(MP)`. -/
noncomputable def edgeUsage [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (x : FeasibleCycle G t q → ℝ) (e : Sym2 V) : ℝ :=
  ∑ C : FeasibleCycle G t q, if e ∈ C.1.edgeSet then x C else 0

lemma edgeUsage_def [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (x : FeasibleCycle G t q → ℝ) (e : Sym2 V) :
    edgeUsage x e = ∑ C : FeasibleCycle G t q, if e ∈ C.1.edgeSet then x C else 0 := by rfl

@[simp, grind =] lemma edgeUsage_apply [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} (x : FeasibleCycle G t q → ℝ) (e : Sym2 V) :
    edgeUsage x e = ∑ C : FeasibleCycle G t q, if e ∈ C.1.edgeSet then x C else 0 := by rfl

/-- Implicit edge variable $x_e = \sum_{C \in \Omega' : e \in E(C)} \lambda_C$ on `(RMP)`. -/
def rmpEdgeUsage [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (x : Ω' → ℝ) (e : Sym2 V) : ℝ :=
  ∑ C : Ω', if e ∈ C.1.1.edgeSet then x C else 0

lemma rmpEdgeUsage_def [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (x : Ω' → ℝ) (e : Sym2 V) :
    rmpEdgeUsage Ω' x e = ∑ C : Ω', if e ∈ C.1.1.edgeSet then x C else 0 := by rfl

@[simp, grind =] lemma rmpEdgeUsage_apply [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (Ω' : Finset (FeasibleCycle G t q)) (x : Ω' → ℝ) (e : Sym2 V) :
    rmpEdgeUsage Ω' x e = ∑ C : Ω', if e ∈ C.1.1.edgeSet then x C else 0 := by rfl

/-- Zero-extension of an `(RMP)` vector preserves implicit edge usage. -/
theorem edgeUsage_extendColumns [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (Ω' : Finset (FeasibleCycle G t q)) (x : Ω' → ℝ) (e : Sym2 V) :
    edgeUsage (extendColumns Ω' x) e = rmpEdgeUsage Ω' x e := by
  rw [edgeUsage_apply, rmpEdgeUsage_apply]
  rw [← Finset.sum_subset (Finset.subset_univ Ω') (fun C _ hC ↦ by
    simp [extendColumns_apply_of_notMem Ω' x hC])]
  rw [← Finset.sum_attach Ω', ← Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun ⟨C, hC⟩ _ ↦ by rw [extendColumns_apply_of_mem Ω' x hC]

/-- For any cycle partition `P`, `edgeUsage (cyclePartitionIndicator P) e` is `1` if some cycle in
`P` traverses `e` and `0` otherwise. -/
theorem edgeUsage_cyclePartitionIndicator [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P)
    (e : Sym2 V) :
    edgeUsage (cyclePartitionIndicator P) e =
      if ∃ C ∈ P, e ∈ C.1.edgeSet then 1 else 0 := by
  classical
  rw [edgeUsage_apply]
  split_ifs with hex
  · obtain ⟨C₀, hC₀P, heC₀⟩ := hex
    rw [Finset.sum_eq_single C₀]
    · simp [cyclePartitionIndicator_apply, hC₀P, heC₀]
    · intro C _ hne
      split_ifs with heC
      · rw [cyclePartitionIndicator_apply]
        refine ite_eq_right_iff.mpr fun hCP ↦ absurd ?_ hne
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨_, _, huniq⟩ := isCyclePartition_iff_existsUnique.mp hP u
          exact (huniq C ⟨hCP, (ElementaryCycle.mem_nodes_of_mem_edgeSet heC).1⟩).trans
            (huniq C₀ ⟨hC₀P, (ElementaryCycle.mem_nodes_of_mem_edgeSet heC₀).1⟩).symm
      · rfl
    · intro h; exact absurd (Finset.mem_univ C₀) h
  · push Not at hex
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    split_ifs with heC
    · rw [cyclePartitionIndicator_apply]
      exact ite_eq_right_iff.mpr fun hCP ↦ absurd heC (hex C hCP)
    · rfl

/-- On any cycle partition `P`, every implicit edge variable takes value in `{0, 1}`. -/
theorem edgeUsage_cyclePartitionIndicator_mem_zero_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} {P : Finset (FeasibleCycle G t q)}
    (hP : IsCyclePartition P) (e : Sym2 V) :
    edgeUsage (cyclePartitionIndicator P) e ∈ ({0, 1} : Set ℝ) := by
  classical
  rw [edgeUsage_cyclePartitionIndicator hP e]
  split_ifs <;> simp

/-- Branch-and-bound state for edge branching: sets of deleted ($x_e = 0$) and fixed ($x_e = 1$)
edges (`main.tex:765–766`). -/
@[ext]
structure EdgeBranchState (V : Type*) where
  /-- Set of deleted edges forbidden from appearing in any cycle ($x_e = 0$). -/
  deleted : Finset (Sym2 V)
  /-- Set of fixed edges forced to appear whenever either endpoint is visited ($x_e = 1$). -/
  fixed : Finset (Sym2 V)

namespace EdgeBranchState

/-- Empty edge-branching state at the root node. -/
def empty : EdgeBranchState V := ⟨∅, ∅⟩

@[simp, grind =] lemma empty_deleted : (empty : EdgeBranchState V).deleted = ∅ := by rfl
@[simp, grind =] lemma empty_fixed : (empty : EdgeBranchState V).fixed = ∅ := by rfl

/-- Down-branch update adding `e` to the deleted edge set ($x_e = 0$). -/
def addDeleted [DecidableEq V] (st : EdgeBranchState V) (e : Sym2 V) : EdgeBranchState V :=
  ⟨insert e st.deleted, st.fixed⟩

@[simp, grind =] lemma addDeleted_deleted [DecidableEq V] (st : EdgeBranchState V) (e : Sym2 V) :
    (st.addDeleted e).deleted = insert e st.deleted := by rfl

@[simp, grind =] lemma addDeleted_fixed [DecidableEq V] (st : EdgeBranchState V) (e : Sym2 V) :
    (st.addDeleted e).fixed = st.fixed := by rfl

/-- Up-branch update adding `e` to the fixed edge set ($x_e = 1$). -/
def addFixed [DecidableEq V] (st : EdgeBranchState V) (e : Sym2 V) : EdgeBranchState V :=
  ⟨st.deleted, insert e st.fixed⟩

@[simp, grind =] lemma addFixed_deleted [DecidableEq V] (st : EdgeBranchState V) (e : Sym2 V) :
    (st.addFixed e).deleted = st.deleted := by rfl

@[simp, grind =] lemma addFixed_fixed [DecidableEq V] (st : EdgeBranchState V) (e : Sym2 V) :
    (st.addFixed e).fixed = insert e st.fixed := by rfl

end EdgeBranchState

/-- Predicate asserting that an elementary cycle `C` respects edge-branching decisions `st`:
it uses no deleted edge, and whenever it visits an endpoint of a fixed edge it traverses that
edge (`main.tex:765–766`). -/
def RespectsEdgeBranch [DecidableEq V] {G : SimpleGraph V} (st : EdgeBranchState V)
    (C : ElementaryCycle G) : Prop :=
  (∀ e ∈ st.deleted, e ∉ C.edgeSet) ∧
    (∀ e ∈ st.fixed, (∃ v ∈ e, v ∈ C.nodes) → e ∈ C.edgeSet)

lemma respectsEdgeBranch_def [DecidableEq V] {G : SimpleGraph V} (st : EdgeBranchState V)
    (C : ElementaryCycle G) :
    RespectsEdgeBranch st C =
      ((∀ e ∈ st.deleted, e ∉ C.edgeSet) ∧
        (∀ e ∈ st.fixed, (∃ v ∈ e, v ∈ C.nodes) → e ∈ C.edgeSet)) := by rfl

@[simp, grind =] lemma respectsEdgeBranch_iff [DecidableEq V] {G : SimpleGraph V}
    {st : EdgeBranchState V} {C : ElementaryCycle G} :
    RespectsEdgeBranch st C ↔
      (∀ e ∈ st.deleted, e ∉ C.edgeSet) ∧
        (∀ e ∈ st.fixed, (∃ v ∈ e, v ∈ C.nodes) → e ∈ C.edgeSet) := by rfl

theorem respectsEdgeBranch_empty [DecidableEq V] {G : SimpleGraph V}
    (C : ElementaryCycle G) : RespectsEdgeBranch EdgeBranchState.empty C := by
  simp [respectsEdgeBranch_iff]

/-- **Binary Edge Branching Soundness (`main.tex:765–766`)**: for any edge `e = s(i, j)` with
`i ≠ j`, branching into `st.addDeleted e` ($x_e = 0$) vs. `st.addFixed e` ($x_e = 1$)
(1) disjointly and exhaustively partitions all `st`-respecting cycle partitions `P`, with
`edgeUsage (cyclePartitionIndicator P) e = 0` in the down branch and `= 1` in the up branch; and
(2) eliminates any `(MP)` primal-feasible LP solution `x` with `0 < edgeUsage x e < 1` from both
child branches. -/
theorem edgeBranch_partition_binary [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} (st : EdgeBranchState V) {i j : V} (_hij : i ≠ j) :
    (∀ P : Finset (FeasibleCycle G t q),
      IsCyclePartition P → (∀ C ∈ P, RespectsEdgeBranch st C.1) →
        let down := ∀ C ∈ P, RespectsEdgeBranch (st.addDeleted s(i, j)) C.1
        let up := ∀ C ∈ P, RespectsEdgeBranch (st.addFixed s(i, j)) C.1
        ¬ (down ∧ up) ∧ (down ∨ up) ∧
          (down ↔ edgeUsage (cyclePartitionIndicator P) s(i, j) = 0) ∧
          (up ↔ edgeUsage (cyclePartitionIndicator P) s(i, j) = 1)) ∧
    (∀ x : FeasibleCycle G t q → ℝ,
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x →
      0 < edgeUsage x s(i, j) → edgeUsage x s(i, j) < 1 →
        ¬ (∀ C : FeasibleCycle G t q, ¬ RespectsEdgeBranch (st.addDeleted s(i, j)) C.1 →
            x C = 0) ∧
        ¬ (∀ C : FeasibleCycle G t q, ¬ RespectsEdgeBranch (st.addFixed s(i, j)) C.1 →
            x C = 0)) := by
  classical
  constructor
  · intro P hP hst
    have hdown_iff : (∀ C ∈ P, RespectsEdgeBranch (st.addDeleted s(i, j)) C.1) ↔
        edgeUsage (cyclePartitionIndicator P) s(i, j) = 0 := by
      rw [edgeUsage_cyclePartitionIndicator hP s(i, j)]
      constructor
      · intro hd
        refine ite_eq_right_iff.mpr fun ⟨C, hCP, he⟩ ↦
          absurd he ((hd C hCP).1 s(i, j) (Finset.mem_insert_self _ _))
      · intro h0 C hCP
        refine ⟨fun e he ↦ ?_, (hst C hCP).2⟩
        rcases Finset.mem_insert.mp he with rfl | he'
        · intro heC; simp [show ∃ C ∈ P, s(i, j) ∈ C.1.edgeSet from ⟨C, hCP, heC⟩] at h0
        · exact (hst C hCP).1 e he'
    have hup_iff : (∀ C ∈ P, RespectsEdgeBranch (st.addFixed s(i, j)) C.1) ↔
        edgeUsage (cyclePartitionIndicator P) s(i, j) = 1 := by
      rw [edgeUsage_cyclePartitionIndicator hP s(i, j)]
      constructor
      · intro hu
        obtain ⟨C₀, ⟨hC₀P, hiC₀⟩, _⟩ := isCyclePartition_iff_existsUnique.mp hP i
        have he₀ : s(i, j) ∈ C₀.1.edgeSet :=
          (hu C₀ hC₀P).2 s(i, j) (Finset.mem_insert_self _ _) ⟨i, Sym2.mem_mk_left i j, hiC₀⟩
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨C₀, hC₀P, he₀⟩ h
      · intro h1 C hCP
        have hex : ∃ C₀ ∈ P, s(i, j) ∈ C₀.1.edgeSet := by
          by_contra h; simp [h] at h1
        obtain ⟨C₀, hC₀P, he₀⟩ := hex
        obtain ⟨hi₀, hj₀⟩ := ElementaryCycle.mem_nodes_of_mem_edgeSet he₀
        refine ⟨(hst C hCP).1, fun e he hv ↦ ?_⟩
        rcases Finset.mem_insert.mp he with rfl | he'
        · obtain ⟨v, hv_mem, hvC⟩ := hv
          rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
          · obtain ⟨_, _, huniq⟩ := isCyclePartition_iff_existsUnique.mp hP v
            have hEq : C = C₀ := (huniq C ⟨hCP, hvC⟩).trans (huniq C₀ ⟨hC₀P, hi₀⟩).symm
            exact hEq ▸ he₀
          · obtain ⟨_, _, huniq⟩ := isCyclePartition_iff_existsUnique.mp hP v
            have hEq : C = C₀ := (huniq C ⟨hCP, hvC⟩).trans (huniq C₀ ⟨hC₀P, hj₀⟩).symm
            exact hEq ▸ he₀
        · exact (hst C hCP).2 e he' hv
    have h01 := edgeUsage_cyclePartitionIndicator_mem_zero_one hP s(i, j)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h01
    refine ⟨fun ⟨hd, hu⟩ ↦ ?_, ?_, hdown_iff, hup_iff⟩
    · rw [hdown_iff] at hd; rw [hup_iff] at hu; linarith
    · rcases h01 with h0 | h1
      · exact Or.inl (hdown_iff.mpr h0)
      · exact Or.inr (hup_iff.mpr h1)
  · intro x hx hpos hlt
    refine ⟨fun hd ↦ ?_, fun hu ↦ ?_⟩
    · have h0 : edgeUsage x s(i, j) = 0 := by
        rw [edgeUsage_apply]
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        split_ifs with heC
        · exact hd C fun h ↦ h.1 s(i, j) (Finset.mem_insert_self _ _) heC
        · rfl
      linarith
    · have hrow := congrFun hx.mulVec_eq i
      have h1 : edgeUsage x s(i, j) = 1 := by
        rw [← hrow, edgeUsage_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [mpMatrix_apply, cycleIncidence_apply]
        by_cases heC : s(i, j) ∈ C.1.edgeSet
        · have hiC : i ∈ C.1.nodes := (ElementaryCycle.mem_nodes_of_mem_edgeSet heC).1
          simp [heC, hiC]
        · by_cases hiC : i ∈ C.1.nodes
          · have hx0 : x C = 0 := hu C fun h ↦
              heC (h.2 s(i, j) (Finset.mem_insert_self _ _) ⟨i, Sym2.mem_mk_left i j, hiC⟩)
            simp [heC, hiC, hx0]
          · simp [heC, hiC]
      linarith

/-- Soundness of skipping deleted edges in pricing (`main.tex:768`): in the edge-deleted subgraph
`G' = G.deleteEdges st.deleted`, a valid label `ValidLabel G' t q π s ℓ` is equivalently a
`ValidLabel G t q π s ℓ` whose walk steps avoid `st.deleted`, and every closed or bidirectionally
merged cycle produced in `G'` contains no edge of `st.deleted`. -/
theorem edgeBranch_deleted_extension_sound [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q π : V → ℝ} (st : EdgeBranchState V) (s : V) :
    (∀ ℓ : PathLabel V,
      ValidLabel (G.deleteEdges (st.deleted : Set (Sym2 V))) t q π s ℓ ↔
        ValidLabel G t q π s ℓ ∧
          (ℓ.tail = [s] ∨ (s :: ℓ.tail).IsChain (fun u v ↦ s(u, v) ∉ st.deleted))) ∧
    (∀ (ℓ : PathLabel V) (hv : ValidLabel (G.deleteEdges (st.deleted : Set (Sym2 V))) t q π s ℓ)
      (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s),
      ∀ e ∈ st.deleted, e ∉ (hv.toElementaryCycle hne hlast).edgeSet) ∧
    (∀ (ℓ_a ℓ_b : PathLabel V)
      (hva : ValidLabel (G.deleteEdges (st.deleted : Set (Sym2 V))) t q π s ℓ_a)
      (hvb : ValidLabel (G.deleteEdges (st.deleted : Set (Sym2 V))) t q π s ℓ_b)
      (hm : CanMerge s ℓ_a ℓ_b),
      ∀ e ∈ st.deleted, e ∉ (mergeLabels hva hvb hm).edgeSet) := by
  refine ⟨fun ℓ ↦ ⟨fun hv ↦ ⟨⟨hv.tail_nodup, hv.start_notMem_dropLast,
    hv.walk_or_singleton.imp_right fun hc ↦ hc.imp fun _ _ h ↦ (SimpleGraph.deleteEdges_adj.mp h).1,
    hv.nodes_eq, hv.last_eq, hv.redCost_eq, hv.time_eq, hv.minCrit_eq⟩,
    hv.walk_or_singleton.imp_right fun hc ↦
      hc.imp fun _ _ h ↦ (SimpleGraph.deleteEdges_adj.mp h).2⟩,
    fun ⟨hv, hdel⟩ ↦ ⟨hv.tail_nodup, hv.start_notMem_dropLast, ?_, hv.nodes_eq, hv.last_eq,
      hv.redCost_eq, hv.time_eq, hv.minCrit_eq⟩⟩, ?_, ?_⟩
  · rcases hv.walk_or_singleton with h1 | hc
    · exact Or.inl h1
    · rcases hdel with h1 | hd
      · exact Or.inl h1
      · right
        rw [List.isChain_iff_getElem] at hc hd ⊢
        intro i hi
        exact SimpleGraph.deleteEdges_adj.mpr ⟨hc i hi, hd i hi⟩
  · intro ℓ hv hne hlast e he hmem
    have hge := ElementaryCycle.edgeSet_subset_graph_edgeSet (hv.toElementaryCycle hne hlast) hmem
    rw [SimpleGraph.edgeSet_deleteEdges] at hge
    exact hge.2 he
  · intro ℓ_a ℓ_b hva hvb hm e he hmem
    have hge := ElementaryCycle.edgeSet_subset_graph_edgeSet (mergeLabels hva hvb hm) hmem
    rw [SimpleGraph.edgeSet_deleteEdges] at hge
    exact hge.2 he

/-- Soundness of forced extension along fixed edges (`main.tex:769`): if `s(v, w) ∈ st.fixed` and
an elementary cycle `C` respecting `st` visits `v`, then `s(v, w) ∈ C.edgeSet`, `w ∈ C.nodes`, and
in any rooted representative `c` of `C`, `w` is adjacent to `v` along the cyclic vertex order. -/
theorem edgeBranch_fixed_extension_forced [DecidableEq V] {G : SimpleGraph V}
    {st : EdgeBranchState V} {C : ElementaryCycle G} (hC : RespectsEdgeBranch st C) {v w : V}
    (hfix : s(v, w) ∈ st.fixed) (hv : v ∈ C.nodes) :
    s(v, w) ∈ C.edgeSet ∧ w ∈ C.nodes ∧
      ∀ c : PreCycle G, ElementaryCycle.mk c = C →
        2 ≤ c.verts.length ∧
        ∃ k : Fin c.verts.length, c.verts[k.1] = v ∧
          (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) = w ∨
           c.verts[(k.1 + c.verts.length - 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) =
             w) := by
  have he : s(v, w) ∈ C.edgeSet := hC.2 s(v, w) hfix ⟨v, Sym2.mem_mk_left v w, hv⟩
  refine ⟨he, (ElementaryCycle.mem_nodes_of_mem_edgeSet he).2, fun c hc ↦ ?_⟩
  subst hc
  rw [ElementaryCycle.edgeSet_mk, PreCycle.edgeFinset_def] at he
  split_ifs at he with hle
  · simp at he
  · have h2 : 2 ≤ c.verts.length := by omega
    rw [List.mem_toFinset, List.mem_ofFn] at he
    obtain ⟨j, hj⟩ := he
    refine ⟨h2, ?_⟩
    rcases Sym2.eq_iff.mp hj.symm with ⟨hvj, hwj⟩ | ⟨hvj, hwj⟩
    · exact ⟨j, hvj.symm, Or.inl hwj.symm⟩
    · let k : Fin c.verts.length := ⟨(j.1 + 1) % c.verts.length, Nat.mod_lt _ c.length_pos⟩
      refine ⟨k, hvj.symm, Or.inr ?_⟩
      have hidx : (k.1 + c.verts.length - 1) % c.verts.length = j.1 := by
        dsimp [k]
        by_cases hlt : j.1 + 1 < c.verts.length
        · rw [Nat.mod_eq_of_lt hlt, show j.1 + 1 + c.verts.length - 1 = j.1 + c.verts.length by
            omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        · have heq : j.1 + 1 = c.verts.length := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      simpa [hidx] using hwj.symm

end EdgeBranching

/-! ### 2. Ryan–Foster Branching and Fractional-Pair Existence (`main.tex:772–783`) -/

section RyanFosterBranching
variable {V : Type*}

/-- Implicit Ryan–Foster pair variable $p_{ij} = \sum_{C \in \Omega : i, j \in V(C)} \lambda_C$
(`main.tex:774`). -/
noncomputable def pairUsage [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (x : FeasibleCycle G t q → ℝ) (i j : V) : ℝ :=
  ∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes ∧ j ∈ C.1.nodes then x C else 0

lemma pairUsage_def [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (x : FeasibleCycle G t q → ℝ) (i j : V) :
    pairUsage x i j =
      ∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes ∧ j ∈ C.1.nodes then x C else 0 := by rfl

@[simp, grind =] lemma pairUsage_apply [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} (x : FeasibleCycle G t q → ℝ) (i j : V) :
    pairUsage x i j =
      ∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes ∧ j ∈ C.1.nodes then x C else 0 := by rfl

theorem pairUsage_comm [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (x : FeasibleCycle G t q → ℝ) (i j : V) :
    pairUsage x i j = pairUsage x j i := by
  simp only [pairUsage_apply, and_comm]

/-- For any cycle partition `P`, `pairUsage (cyclePartitionIndicator P) i j` is `1` if some cycle
in `P` contains both `i` and `j`, and `0` otherwise. -/
theorem pairUsage_cyclePartitionIndicator [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P)
    (i j : V) :
    pairUsage (cyclePartitionIndicator P) i j =
      if ∃ C ∈ P, i ∈ C.1.nodes ∧ j ∈ C.1.nodes then 1 else 0 := by
  classical
  rw [pairUsage_apply]
  split_ifs with hex
  · obtain ⟨C₀, hC₀P, hi₀, hj₀⟩ := hex
    rw [Finset.sum_eq_single C₀]
    · simp [cyclePartitionIndicator_apply, hC₀P, hi₀, hj₀]
    · intro C _ hne
      split_ifs with hij
      · rw [cyclePartitionIndicator_apply]
        refine ite_eq_right_iff.mpr fun hCP ↦ absurd ?_ hne
        obtain ⟨_, _, huniq⟩ := isCyclePartition_iff_existsUnique.mp hP i
        exact (huniq C ⟨hCP, hij.1⟩).trans (huniq C₀ ⟨hC₀P, hi₀⟩).symm
      · rfl
    · intro h; exact absurd (Finset.mem_univ C₀) h
  · push Not at hex
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    split_ifs with hij
    · rw [cyclePartitionIndicator_apply]
      exact ite_eq_right_iff.mpr fun hCP ↦ absurd hij.2 (hex C hCP hij.1)
    · rfl

theorem pairUsage_cyclePartitionIndicator_mem_zero_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} {P : Finset (FeasibleCycle G t q)}
    (hP : IsCyclePartition P) (i j : V) :
    pairUsage (cyclePartitionIndicator P) i j ∈ ({0, 1} : Set ℝ) := by
  classical
  rw [pairUsage_cyclePartitionIndicator hP i j]
  split_ifs <;> simp

/-- Ryan–Foster branch-and-bound state storing symmetric must-sets `M_u` and cannot-sets `C_u`
(`main.tex:777–782`). -/
@[ext]
structure RFBranchState (V : Type*) where
  /-- Must-be-together sets `M_u`: pairs `(u, v)` forced to lie in the same cycle. -/
  must : V → Finset V
  /-- Cannot-be-together sets `C_u`: pairs `(u, v)` forbidden from lying in the same cycle. -/
  cannot : V → Finset V
  must_symm : ∀ u v, v ∈ must u → u ∈ must v
  cannot_symm : ∀ u v, v ∈ cannot u → u ∈ cannot v

namespace RFBranchState

/-- Empty Ryan–Foster branching state at the root node. -/
def empty : RFBranchState V where
  must := fun _ ↦ ∅
  cannot := fun _ ↦ ∅
  must_symm := fun _ _ h ↦ by simp at h
  cannot_symm := fun _ _ h ↦ by simp at h

@[simp, grind =] lemma empty_must (u : V) : (empty : RFBranchState V).must u = ∅ := by rfl
@[simp, grind =] lemma empty_cannot (u : V) : (empty : RFBranchState V).cannot u = ∅ := by rfl

/-- Add a cannot-pair `(i, j)` enforcing $p_{ij} = 0$ (`main.tex:780`). -/
def addCannot [DecidableEq V] (rf : RFBranchState V) (i j : V) : RFBranchState V where
  must := rf.must
  cannot := fun u ↦ rf.cannot u ∪ (if u = i then {j} else ∅) ∪ (if u = j then {i} else ∅)
  must_symm := rf.must_symm
  cannot_symm := fun u v h ↦ by
    simp only [Finset.mem_union] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (rf.cannot_symm u v h))
    · split_ifs at h with hui
      · subst hui; rw [Finset.mem_singleton] at h; subst h; simp
      · simp at h
    · split_ifs at h with huj
      · subst huj; rw [Finset.mem_singleton] at h; subst h; simp
      · simp at h

@[simp, grind =] lemma addCannot_must [DecidableEq V] (rf : RFBranchState V) (i j u : V) :
    (rf.addCannot i j).must u = rf.must u := by rfl

@[simp, grind =] lemma mem_addCannot_cannot [DecidableEq V] (rf : RFBranchState V) (i j u v : V) :
    v ∈ (rf.addCannot i j).cannot u ↔ v ∈ rf.cannot u ∨ (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  change v ∈ rf.cannot u ∪ (if u = i then {j} else ∅) ∪ (if u = j then {i} else ∅) ↔ _
  simp only [Finset.mem_union]
  split_ifs <;> simp_all

/-- Add a must-pair `(i, j)` enforcing $p_{ij} = 1$ (`main.tex:781`). -/
def addMust [DecidableEq V] (rf : RFBranchState V) (i j : V) : RFBranchState V where
  must := fun u ↦ rf.must u ∪ (if u = i then {j} else ∅) ∪ (if u = j then {i} else ∅)
  cannot := rf.cannot
  must_symm := fun u v h ↦ by
    simp only [Finset.mem_union] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (rf.must_symm u v h))
    · split_ifs at h with hui
      · subst hui; rw [Finset.mem_singleton] at h; subst h; simp
      · simp at h
    · split_ifs at h with huj
      · subst huj; rw [Finset.mem_singleton] at h; subst h; simp
      · simp at h
  cannot_symm := rf.cannot_symm

@[simp, grind =] lemma addMust_cannot [DecidableEq V] (rf : RFBranchState V) (i j u : V) :
    (rf.addMust i j).cannot u = rf.cannot u := by rfl

@[simp, grind =] lemma mem_addMust_must [DecidableEq V] (rf : RFBranchState V) (i j u v : V) :
    v ∈ (rf.addMust i j).must u ↔ v ∈ rf.must u ∨ (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  change v ∈ rf.must u ∪ (if u = i then {j} else ∅) ∪ (if u = j then {i} else ∅) ↔ _
  simp only [Finset.mem_union]
  split_ifs <;> simp_all

end RFBranchState

/-- Predicate asserting that an elementary cycle `C` respects Ryan–Foster branching state `rf`
(`main.tex:780–781`). -/
def RespectsRFBranch [DecidableEq V] {G : SimpleGraph V} (rf : RFBranchState V)
    (C : ElementaryCycle G) : Prop :=
  (∀ u ∈ C.nodes, ∀ v ∈ rf.must u, v ∈ C.nodes) ∧
    (∀ u ∈ C.nodes, ∀ v ∈ rf.cannot u, v ∉ C.nodes)

lemma respectsRFBranch_def [DecidableEq V] {G : SimpleGraph V} (rf : RFBranchState V)
    (C : ElementaryCycle G) :
    RespectsRFBranch rf C =
      ((∀ u ∈ C.nodes, ∀ v ∈ rf.must u, v ∈ C.nodes) ∧
        (∀ u ∈ C.nodes, ∀ v ∈ rf.cannot u, v ∉ C.nodes)) := by rfl

@[simp, grind =] lemma respectsRFBranch_iff [DecidableEq V] {G : SimpleGraph V}
    {rf : RFBranchState V} {C : ElementaryCycle G} :
    RespectsRFBranch rf C ↔
      (∀ u ∈ C.nodes, ∀ v ∈ rf.must u, v ∈ C.nodes) ∧
        (∀ u ∈ C.nodes, ∀ v ∈ rf.cannot u, v ∉ C.nodes) := by rfl

theorem respectsRFBranch_empty [DecidableEq V] {G : SimpleGraph V}
    (C : ElementaryCycle G) : RespectsRFBranch RFBranchState.empty C := by
  simp [respectsRFBranch_iff]

/-- **Binary Ryan–Foster Branching Soundness (`main.tex:779–782`)**: for `i ≠ j`, branching into
`rf.addCannot i j` ($p_{ij} = 0$) vs. `rf.addMust i j` ($p_{ij} = 1$) disjointly and exhaustively
partitions all `rf`-respecting cycle partitions and eliminates any `(MP)` primal-feasible `x`
with `0 < pairUsage x i j < 1` from both child branches. -/
theorem rfBranch_partition_binary [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} (rf : RFBranchState V) {i j : V} (_hij : i ≠ j) :
    (∀ P : Finset (FeasibleCycle G t q),
      IsCyclePartition P → (∀ C ∈ P, RespectsRFBranch rf C.1) →
        let diff := ∀ C ∈ P, RespectsRFBranch (rf.addCannot i j) C.1
        let same := ∀ C ∈ P, RespectsRFBranch (rf.addMust i j) C.1
        ¬ (diff ∧ same) ∧ (diff ∨ same) ∧
          (diff ↔ pairUsage (cyclePartitionIndicator P) i j = 0) ∧
          (same ↔ pairUsage (cyclePartitionIndicator P) i j = 1)) ∧
    (∀ x : FeasibleCycle G t q → ℝ,
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x →
      0 < pairUsage x i j → pairUsage x i j < 1 →
        ¬ (∀ C : FeasibleCycle G t q, ¬ RespectsRFBranch (rf.addCannot i j) C.1 → x C = 0) ∧
        ¬ (∀ C : FeasibleCycle G t q, ¬ RespectsRFBranch (rf.addMust i j) C.1 → x C = 0)) := by
  classical
  constructor
  · intro P hP hrf
    have hdiff_iff : (∀ C ∈ P, RespectsRFBranch (rf.addCannot i j) C.1) ↔
        pairUsage (cyclePartitionIndicator P) i j = 0 := by
      rw [pairUsage_cyclePartitionIndicator hP i j]
      constructor
      · intro hd
        refine ite_eq_right_iff.mpr fun ⟨C, hCP, hiC, hjC⟩ ↦
          absurd hjC ((hd C hCP).2 i hiC j (by simp))
      · intro h0 C hCP
        refine ⟨(hrf C hCP).1, fun u hu v hv hvC ↦ ?_⟩
        rw [RFBranchState.mem_addCannot_cannot] at hv
        rcases hv with hv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hrf C hCP).2 u hu v hv hvC
        · simp [show ∃ C ∈ P, u ∈ C.1.nodes ∧ v ∈ C.1.nodes from ⟨C, hCP, hu, hvC⟩] at h0
        · simp [show ∃ C ∈ P, v ∈ C.1.nodes ∧ u ∈ C.1.nodes from ⟨C, hCP, hvC, hu⟩] at h0
    have hsame_iff : (∀ C ∈ P, RespectsRFBranch (rf.addMust i j) C.1) ↔
        pairUsage (cyclePartitionIndicator P) i j = 1 := by
      rw [pairUsage_cyclePartitionIndicator hP i j]
      constructor
      · intro hs
        obtain ⟨C₀, ⟨hC₀P, hiC₀⟩, _⟩ := isCyclePartition_iff_existsUnique.mp hP i
        have hjC₀ : j ∈ C₀.1.nodes := (hs C₀ hC₀P).1 i hiC₀ j (by simp)
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨C₀, hC₀P, hiC₀, hjC₀⟩ h
      · intro h1 C hCP
        have hex : ∃ C₀ ∈ P, i ∈ C₀.1.nodes ∧ j ∈ C₀.1.nodes := by
          by_contra h; simp [h] at h1
        obtain ⟨C₀, hC₀P, hi₀, hj₀⟩ := hex
        refine ⟨fun u hu v hv ↦ ?_, (hrf C hCP).2⟩
        rw [RFBranchState.mem_addMust_must] at hv
        rcases hv with hv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hrf C hCP).1 u hu v hv
        · obtain ⟨_, _, huniq⟩ := isCyclePartition_iff_existsUnique.mp hP u
          exact ((huniq C ⟨hCP, hu⟩).trans (huniq C₀ ⟨hC₀P, hi₀⟩).symm) ▸ hj₀
        · obtain ⟨_, _, huniq⟩ := isCyclePartition_iff_existsUnique.mp hP u
          exact ((huniq C ⟨hCP, hu⟩).trans (huniq C₀ ⟨hC₀P, hj₀⟩).symm) ▸ hi₀
    have h01 := pairUsage_cyclePartitionIndicator_mem_zero_one hP i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h01
    refine ⟨fun ⟨hd, hs⟩ ↦ ?_, ?_, hdiff_iff, hsame_iff⟩
    · rw [hdiff_iff] at hd; rw [hsame_iff] at hs; linarith
    · rcases h01 with h0 | h1
      · exact Or.inl (hdiff_iff.mpr h0)
      · exact Or.inr (hsame_iff.mpr h1)
  · intro x hx hpos hlt
    refine ⟨fun hd ↦ ?_, fun hs ↦ ?_⟩
    · have h0 : pairUsage x i j = 0 := by
        rw [pairUsage_apply]
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        split_ifs with hij
        · exact hd C fun h ↦ h.2 i hij.1 j (by simp) hij.2
        · rfl
      linarith
    · have hrow := congrFun hx.mulVec_eq i
      have h1 : pairUsage x i j = 1 := by
        rw [← hrow, pairUsage_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [mpMatrix_apply, cycleIncidence_apply]
        by_cases hiC : i ∈ C.1.nodes
        · by_cases hjC : j ∈ C.1.nodes
          · simp [hiC, hjC]
          · have hx0 : x C = 0 := hs C fun h ↦ hjC (h.1 i hiC j (by simp))
            simp [hiC, hjC, hx0]
        · simp [hiC]
      linarith

private lemma pairUsage_bounds_of_witness [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x)
    {C₁ C₂ : FeasibleCycle G t q} {i j : V} (hx₁ : 0 < x C₁) (hx₂ : 0 < x C₂)
    (hi₁ : i ∈ C₁.1.nodes) (hj₁ : j ∈ C₁.1.nodes) (hi₂ : i ∈ C₂.1.nodes) (hj₂ : j ∉ C₂.1.nodes) :
    i ≠ j ∧ 0 < pairUsage x i j ∧ pairUsage x i j < 1 := by
  have hij : i ≠ j := fun h ↦ hj₂ (h ▸ hi₂)
  have hlow : 0 < pairUsage x i j := by
    rw [pairUsage_apply]
    have hle : (if i ∈ C₁.1.nodes ∧ j ∈ C₁.1.nodes then x C₁ else 0) ≤
        ∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes ∧ j ∈ C.1.nodes then x C else 0 :=
      Finset.single_le_sum (f := fun C : FeasibleCycle G t q ↦
          if i ∈ C.1.nodes ∧ j ∈ C.1.nodes then x C else 0)
        (fun C _ ↦ by split_ifs <;> [exact hx.nonneg C; exact le_rfl]) (Finset.mem_univ C₁)
    simp only [hi₁, hj₁, and_self, ↓reduceIte] at hle
    linarith
  have hup : pairUsage x i j < 1 := by
    have hrow := congrFun hx.mulVec_eq i
    have hsum_i : (∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes then x C else 0) = 1 := by
      rw [← hrow, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [mpMatrix_apply, cycleIncidence_apply]; split_ifs <;> simp
    have hlt_sum : (∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes ∧ j ∈ C.1.nodes then x C else 0) <
        ∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes then x C else 0 :=
      Finset.sum_lt_sum
        (fun C _ ↦ by split_ifs <;> first | exact le_rfl | exact hx.nonneg C | tauto)
        ⟨C₂, Finset.mem_univ C₂, by simp [hi₂, hj₂, hx₂]⟩
    rw [pairUsage_apply]; linarith
  exact ⟨hij, hlow, hup⟩

/-- **Ryan–Foster Fractional-Pair Existence Theorem**: if `x` is `(MP)` primal-feasible with a
fractional component `0 < x C₁ < 1` and distinct positive-support cycles have distinct vertex sets,
then there exists a distinct node pair `(i, j)` with `0 < pairUsage x i j < 1`. -/
theorem exists_fractional_pair_of_distinct_nodes [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x)
    (hfrac : ∃ C₁ : FeasibleCycle G t q, 0 < x C₁ ∧ x C₁ < 1)
    (hdist : ∀ C₁ C₂ : FeasibleCycle G t q,
      0 < x C₁ → 0 < x C₂ → C₁.1.nodes = C₂.1.nodes → C₁ = C₂) :
    ∃ i j : V, i ≠ j ∧ 0 < pairUsage x i j ∧ pairUsage x i j < 1 := by
  obtain ⟨C₁, hx₁_pos, hx₁_lt⟩ := hfrac
  obtain ⟨i, hi₁⟩ := C₁.1.nodes_nonempty
  have hrow := congrFun hx.mulVec_eq i
  have hsum_i : (∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes then x C else 0) = 1 := by
    rw [← hrow, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [mpMatrix_apply, cycleIncidence_apply]; split_ifs <;> simp
  have hex₂ : ∃ C₂ : FeasibleCycle G t q, C₂ ≠ C₁ ∧ i ∈ C₂.1.nodes ∧ 0 < x C₂ := by
    by_contra hall; push Not at hall
    have heq : (∑ C : FeasibleCycle G t q, if i ∈ C.1.nodes then x C else 0) = x C₁ := by
      rw [Finset.sum_eq_single C₁]
      · simp [hi₁]
      · intro C _ hne
        split_ifs with hiC
        · exact le_antisymm (hall C hne hiC) (hx.nonneg C)
        · rfl
      · intro h; exact absurd (Finset.mem_univ C₁) h
    linarith
  obtain ⟨C₂, hne, hi₂, hx₂_pos⟩ := hex₂
  have hnodes_ne : C₁.1.nodes ≠ C₂.1.nodes := fun heq ↦ hne (hdist C₂ C₁ hx₂_pos hx₁_pos heq.symm)
  have hdiff : (∃ j ∈ C₁.1.nodes, j ∉ C₂.1.nodes) ∨ (∃ j ∈ C₂.1.nodes, j ∉ C₁.1.nodes) := by
    by_contra h; push Not at h
    exact hnodes_ne (Finset.Subset.antisymm h.1 h.2)
  rcases hdiff with ⟨j, hj₁, hj₂⟩ | ⟨j, hj₂, hj₁⟩
  · exact ⟨i, j, pairUsage_bounds_of_witness hx hx₁_pos hx₂_pos hi₁ hj₁ hi₂ hj₂⟩
  · exact ⟨i, j, pairUsage_bounds_of_witness hx hx₂_pos hx₁_pos hi₂ hj₂ hi₁ hj₁⟩

/-- Merging duplicate-node-set columns preserves `(MP)` primal feasibility and objective value while
ensuring distinct positive-support cycles have distinct node sets. -/
theorem exists_distinct_nodes_mp_sol_same_obj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x) :
    ∃ x' : FeasibleCycle G t q → ℝ,
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x' ∧
      (∑ C : FeasibleCycle G t q, x' C) = (∑ C : FeasibleCycle G t q, x C) ∧
      (∀ C₁ C₂ : FeasibleCycle G t q,
        0 < x' C₁ → 0 < x' C₂ → C₁.1.nodes = C₂.1.nodes → C₁ = C₂) := by
  classical
  let repS : Finset V → Option (FeasibleCycle G t q) := fun S ↦
    if h : ∃ C : FeasibleCycle G t q, C.1.nodes = S then some (Classical.choose h) else none
  have hrepS_ex : ∀ C : FeasibleCycle G t q,
      ∃ r : FeasibleCycle G t q, repS C.1.nodes = some r ∧ r.1.nodes = C.1.nodes := fun C ↦ by
    have h : ∃ C' : FeasibleCycle G t q, C'.1.nodes = C.1.nodes := ⟨C, rfl⟩
    refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
    dsimp only [repS]
    split_ifs
    rfl
  let x' : FeasibleCycle G t q → ℝ := fun C ↦
    if repS C.1.nodes = some C then
      ∑ C' : FeasibleCycle G t q, if C'.1.nodes = C.1.nodes then x C' else 0
    else 0
  have hnonneg' : ∀ C, 0 ≤ x' C := fun C ↦ by
    change 0 ≤ if repS C.1.nodes = some C then
      ∑ C' : FeasibleCycle G t q, if C'.1.nodes = C.1.nodes then x C' else 0 else 0
    split_ifs
    · exact Finset.sum_nonneg fun C' _ ↦ by split_ifs <;> [exact hx.nonneg C'; exact le_rfl]
    · exact le_rfl
  have hfiber : ∀ f : Finset V → ℝ,
      (∑ C : FeasibleCycle G t q, f C.1.nodes * x' C) =
        ∑ C : FeasibleCycle G t q, f C.1.nodes * x C := fun f ↦ by
    have hstep1 : (∑ C : FeasibleCycle G t q, f C.1.nodes * x' C) =
        ∑ C : FeasibleCycle G t q, ∑ C' : FeasibleCycle G t q,
          if repS C.1.nodes = some C ∧ C'.1.nodes = C.1.nodes then f C'.1.nodes * x C' else 0 := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      change f C.1.nodes * (if repS C.1.nodes = some C then
          ∑ C' : FeasibleCycle G t q, if C'.1.nodes = C.1.nodes then x C' else 0 else 0) = _
      split_ifs with hrep
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C' _ ↦ ?_
        by_cases hnodes : C'.1.nodes = C.1.nodes <;> simp [hrep, hnodes]
      · rw [mul_zero]
        exact (Finset.sum_eq_zero fun C' _ ↦ by simp [hrep]).symm
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C' _ ↦ ?_
    obtain ⟨r, hr_eq, hr_nodes⟩ := hrepS_ex C'
    rw [Finset.sum_eq_single r]
    · have hcond : repS r.1.nodes = some r ∧ C'.1.nodes = r.1.nodes :=
        ⟨hr_nodes.symm ▸ hr_eq, hr_nodes.symm⟩
      simp [hcond]
    · intro C _ hne
      refine ite_eq_right_iff.mpr fun ⟨hrepC, hnodesC⟩ ↦ absurd ?_ hne
      have hsome : some C = some r := by rw [← hrepC, ← hnodesC, hr_eq]
      exact Option.some.inj hsome
    · intro h; exact absurd (Finset.mem_univ r) h
  refine ⟨x', LinearProgramming.isPrimalFeasible_iff.mpr ⟨funext fun i ↦ ?_, hnonneg'⟩, ?_, ?_⟩
  · have hrow := congrFun hx.mulVec_eq i
    rw [← hrow, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    simpa [mpMatrix_apply, cycleIncidence_apply] using hfiber (fun S ↦ if i ∈ S then 1 else 0)
  · simpa using hfiber (fun _ ↦ 1)
  · intro C₁ C₂ h₁ h₂ hnodes
    have heq₁ : repS C₁.1.nodes = some C₁ := by
      by_contra h
      have h0 : x' C₁ = 0 := by simp [x', h]
      linarith
    have heq₂ : repS C₂.1.nodes = some C₂ := by
      by_contra h
      have h0 : x' C₂ = 0 := by simp [x', h]
      linarith
    have hsome : some C₁ = some C₂ := by rw [← heq₁, hnodes, heq₂]
    exact Option.some.inj hsome

end RyanFosterBranching

/-! ### 3. Symmetry Breaking (`main.tex:799–810`) -/

section SymmetryBreaking
variable {V : Type*} [LinearOrder V]

/-- Strict critical-time order with node-index tie-breaking (`main.tex:801–802`):
`CritLt q u v` iff $q_u < q_v$ or ($q_u = q_v$ and $u < v$). -/
def CritLt (q : V → ℝ) (u v : V) : Prop :=
  q u < q v ∨ (q u = q v ∧ u < v)

lemma critLt_def (q : V → ℝ) (u v : V) :
    CritLt q u v = (q u < q v ∨ (q u = q v ∧ u < v)) := by rfl

@[simp, grind =] lemma critLt_iff {q : V → ℝ} {u v : V} :
    CritLt q u v ↔ q u < q v ∨ (q u = q v ∧ u < v) := by rfl

/-- Non-strict critical-time order with node-index tie-breaking (`main.tex:801–802`). -/
def CritLe (q : V → ℝ) (u v : V) : Prop :=
  CritLt q u v ∨ u = v

lemma critLe_def (q : V → ℝ) (u v : V) : CritLe q u v = (CritLt q u v ∨ u = v) := by rfl

@[simp, grind =] lemma critLe_iff {q : V → ℝ} {u v : V} :
    CritLe q u v ↔ CritLt q u v ∨ u = v := by rfl

theorem critLt_irrefl (q : V → ℝ) (u : V) : ¬ CritLt q u u := by
  simp [critLt_iff]

theorem critLt_asymm {q : V → ℝ} {u v : V} (h : CritLt q u v) : ¬ CritLt q v u := by
  rintro (h1 | ⟨heq, hlt⟩) <;> rcases h with h2 | ⟨heq2, hlt2⟩
  · linarith
  · linarith
  · linarith
  · exact lt_asymm hlt2 hlt

theorem critLt_trans {q : V → ℝ} {u v w : V} (h₁ : CritLt q u v) (h₂ : CritLt q v w) :
    CritLt q u w := by
  rcases h₁ with h1 | ⟨heq1, hlt1⟩ <;> rcases h₂ with h2 | ⟨heq2, hlt2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h2)
  · exact Or.inr ⟨heq1.trans heq2, lt_trans hlt1 hlt2⟩

theorem critLt_trichotomous (q : V → ℝ) (u v : V) :
    CritLt q u v ∨ u = v ∨ CritLt q v u := by
  rcases lt_trichotomy (q u) (q v) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy u v with hlt' | rfl | hgt'
    · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hgt'⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

theorem critLe_refl (q : V → ℝ) (u : V) : CritLe q u u := Or.inr rfl

theorem critLe_antisymm {q : V → ℝ} {u v : V} (h₁ : CritLe q u v) (h₂ : CritLe q v u) :
    u = v := by
  rcases h₁ with h1 | rfl
  · rcases h₂ with h2 | rfl
    · exact absurd h2 (critLt_asymm h1)
    · rfl
  · rfl

theorem critLe_trans {q : V → ℝ} {u v w : V} (h₁ : CritLe q u v) (h₂ : CritLe q v w) :
    CritLe q u w := by
  rcases h₁ with h1 | rfl
  · rcases h₂ with h2 | rfl
    · exact Or.inl (critLt_trans h1 h2)
    · exact Or.inl h1
  · exact h₂

theorem critLe_total (q : V → ℝ) (u v : V) : CritLe q u v ∨ CritLe q v u := by
  rcases critLt_trichotomous q u v with h | rfl | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl h)

theorem not_critLe_of_critLt {q : V → ℝ} {u v : V} (h : CritLt q v u) : ¬ CritLe q u v := by
  rintro (h1 | rfl)
  · exact critLt_asymm h h1
  · exact critLt_irrefl q u h

/-- Canonical starting vertex of an elementary cycle `C`: the unique `CritLt`-minimum vertex in
`C.nodes` (smallest critical time `q`, breaking ties by smallest vertex index;
`main.tex:804`). -/
noncomputable def canonicalStart {G : SimpleGraph V} (q : V → ℝ) (C : ElementaryCycle G) : V := by
  classical
  let S := C.nodes.filter fun v ↦ q v = C.critTime q
  have hS : S.Nonempty := by
    obtain ⟨v, hv, hqv⟩ := C.exists_mem_nodes_critTime_eq q
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hqv⟩⟩
  exact S.min' hS

theorem canonicalStart_mem {G : SimpleGraph V} (q : V → ℝ) (C : ElementaryCycle G) :
    canonicalStart q C ∈ C.nodes := by
  classical
  have hm := Finset.min'_mem (C.nodes.filter fun v ↦ q v = C.critTime q) (by
    obtain ⟨v, hv, hqv⟩ := C.exists_mem_nodes_critTime_eq q
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hqv⟩⟩)
  exact (Finset.mem_filter.mp hm).1

theorem canonicalStart_critTime {G : SimpleGraph V} (q : V → ℝ) (C : ElementaryCycle G) :
    q (canonicalStart q C) = C.critTime q := by
  classical
  have hm := Finset.min'_mem (C.nodes.filter fun v ↦ q v = C.critTime q) (by
    obtain ⟨v, hv, hqv⟩ := C.exists_mem_nodes_critTime_eq q
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hqv⟩⟩)
  exact (Finset.mem_filter.mp hm).2

theorem canonicalStart_le {G : SimpleGraph V} (q : V → ℝ) (C : ElementaryCycle G) {j : V}
    (hj : j ∈ C.nodes) : CritLe q (canonicalStart q C) j := by
  classical
  have hq_eq := canonicalStart_critTime q C
  have hle : C.critTime q ≤ q j := C.critTime_le_of_mem q hj
  rcases lt_or_eq_of_le (hq_eq.symm ▸ hle) with hlt | heq
  · exact Or.inl (Or.inl hlt)
  · have hjS : j ∈ C.nodes.filter fun v ↦ q v = C.critTime q :=
      Finset.mem_filter.mpr ⟨hj, heq.symm.trans hq_eq⟩
    have hmin : canonicalStart q C ≤ j := Finset.min'_le _ j hjS
    rcases lt_or_eq_of_le hmin with hlt' | rfl
    · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
    · exact Or.inr rfl

theorem canonicalStart_unique {G : SimpleGraph V} (q : V → ℝ) (C : ElementaryCycle G) {s : V}
    (hs : s ∈ C.nodes) (hmin : ∀ j ∈ C.nodes, CritLe q s j) : s = canonicalStart q C :=
  critLe_antisymm (hmin (canonicalStart q C) (canonicalStart_mem q C)) (canonicalStart_le q C hs)

/-- **Symmetry-Breaking Partition (`main.tex:804`)**: every feasible cycle `C ∈ Ω` has a unique
starting vertex `s ∈ C.nodes` satisfying `∀ j ∈ C.nodes, CritLe q s j`, namely
`s = canonicalStart q C.1`. -/
theorem symmetryBreaking_partition {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (C : FeasibleCycle G t q) :
    ∃! s : V, s ∈ C.1.nodes ∧ ∀ j ∈ C.1.nodes, CritLe q s j :=
  ⟨canonicalStart q C.1, ⟨canonicalStart_mem q C.1, fun _ hj ↦ canonicalStart_le q C.1 hj⟩,
    fun _ ⟨hs, hmin⟩ ↦ canonicalStart_unique q C.1 hs hmin⟩

/-- **Skipping pricing under fixed edges (`main.tex:809`)**: if `s(s, j) ∈ st.fixed` and
`CritLt q j s`, then no feasible cycle `C` respecting `st` has `canonicalStart q C.1 = s`. -/
theorem skip_pricing_of_fixed_edge {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    {st : EdgeBranchState V} {s j : V} (hfix : s(s, j) ∈ st.fixed) (hlt : CritLt q j s)
    (C : FeasibleCycle G t q) (hC : RespectsEdgeBranch st C.1) :
    canonicalStart q C.1 ≠ s := by
  intro heq
  have hs : s ∈ C.1.nodes := heq ▸ canonicalStart_mem q C.1
  have hedge : s(s, j) ∈ C.1.edgeSet := hC.2 s(s, j) hfix ⟨s, Sym2.mem_mk_left s j, hs⟩
  have hj : j ∈ C.1.nodes := (ElementaryCycle.mem_nodes_of_mem_edgeSet hedge).2
  exact not_critLe_of_critLt hlt (heq ▸ canonicalStart_le q C.1 hj)

/-- **Skipping pricing under Ryan–Foster must-sets (`main.tex:810`)**: if `j ∈ rf.must s` and
`CritLt q j s`, then no feasible cycle `C` respecting `rf` has `canonicalStart q C.1 = s`. -/
theorem skip_pricing_of_rf_must {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    {rf : RFBranchState V} {s j : V} (hmust : j ∈ rf.must s) (hlt : CritLt q j s)
    (C : FeasibleCycle G t q) (hC : RespectsRFBranch rf C.1) :
    canonicalStart q C.1 ≠ s := by
  intro heq
  have hs : s ∈ C.1.nodes := heq ▸ canonicalStart_mem q C.1
  have hj : j ∈ C.1.nodes := hC.1 s hs j hmust
  exact not_critLe_of_critLt hlt (heq ▸ canonicalStart_le q C.1 hj)

end SymmetryBreaking

end Papers.arxiv_2607_15837
